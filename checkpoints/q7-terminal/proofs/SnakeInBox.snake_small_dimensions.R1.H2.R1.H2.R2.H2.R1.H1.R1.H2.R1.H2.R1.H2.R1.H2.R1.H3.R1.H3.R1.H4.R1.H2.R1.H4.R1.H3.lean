import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (leaf 72020360486915))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 643768717489364360317315907589) (leaf 4276485))) (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 40134925950983)) (.fork (leaf 40134925950981) (.fork (leaf 40134926016521) (leaf 653673446876986924340606976004)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 4260105) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 42334217707533)))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 43433863553039)) (.fork (leaf 25840603750407) (leaf 668530540958528860065840054278))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 61028197326863)) (.fork (leaf 4210959) (leaf 4260111))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309263) (leaf 79716807745551)) (.fork (leaf 46731190509573) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040142859982382211090) (leaf 683387635040034771392100712452)) (.fork (leaf 64327134912533) (leaf 4243733)))) (.fork (.fork (.fork (leaf 4276501) (leaf 4325653)) (.fork (leaf 4342037) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 65426780774423)) (.fork (leaf 4210967) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 34636831121435) (leaf 52228882915351)))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52231030431771)) (.fork (leaf 708149458509379421723259224078) (leaf 4210975))) (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293649) (leaf 70925010083873))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053)))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 4210983)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4309287)) (.fork (leaf 4358439) (leaf 22542605918217))) (.fork (.fork (leaf 57727112241161) (leaf 57727112224777)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 66527500378153) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4358443)) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4227373) (leaf 4309293)) (.fork (leaf 4358445) (leaf 34637770743847)))) (.fork (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 96211495673895) (leaf 96210421866511))) (.fork (.fork (leaf 96214716899367) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (.fork (leaf 4309295) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 35737416605713)) (.fork (leaf 757673105447744466510940487698) (leaf 757673105447744465411428859922))) (.fork (.fork (leaf 4210995) (leaf 4325683)) (.fork (leaf 99513654485043) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)) (.fork (leaf 4243765) (leaf 4276533))) (.fork (.fork (leaf 100609005346855) (leaf 65425170161703)) (.fork (leaf 100609542250535) (leaf 100613300412471)))) (.fork (.fork (.fork (leaf 100613300346919) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4210999)) (.fork (leaf 35737953558581) (leaf 31339772813353))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558569)) (.fork (leaf 66524816023607) (leaf 66524279136297))) (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 66524279119913) (leaf 66524816023593)))) (.fork (.fork (.fork (leaf 70926620696633) (leaf 34638576050203)) (.fork (leaf 67624193450011) (leaf 35738222026797))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (.fork (leaf 35738356244535) (leaf 35738356244527)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216672815)))) (.fork (.fork (.fork (leaf 70927023349823) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734412161093))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877)) (.fork (leaf 4243781) (leaf 4342085))) (.fork (.fork (leaf 4391237) (leaf 43435608825863)) (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070)))) (.fork (.fork (.fork (leaf 44535523123271) (leaf 52232641437767)) (.fork (leaf 4211015) (leaf 4260167))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 50033081294923)) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 51132458688581) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 54] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 6] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 52232104534087) (leaf 61028197556239)))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (leaf 69826438225999))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4309327) (leaf 53331750412365))) (.fork (.fork (leaf 53331750412361) (leaf 53331750412305)) (.fork (leaf 53331750395977) (leaf 62128917192781)))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 62128917192777)) (.fork (leaf 50033618231379) (leaf 836910939368709852820780105746))) (.fork (.fork (leaf 4211027) (leaf 841863304062557166928214392852)) (.fork (leaf 66528305946709) (.fork (leaf 4342101) (leaf 846815668756404478836625424406)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 846815668756404478836625522758) (leaf 4211031))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 53332287332425)))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 66526963769417)) (.fork (leaf 52233044189211) (leaf 67626206978075))) (.fork (.fork (leaf 52232909905947) (leaf 52232909840411)) (.fork (leaf 50033349713947) (leaf 67626072629275))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 53332555767885) (leaf 53332555702301))) (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (.fork (leaf 52232909938767) (leaf 69825364451407)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051105) (leaf 53332690018385)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332689952801)) (.fork (leaf 53332555800609) (leaf 53332287299617))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (leaf 124801482793059))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (leaf 64328209031237))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4309349)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (.fork (leaf 66527500754985) (leaf 66527500738601)) (.fork (leaf 66528037642281) (leaf 66527500509225)))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (.fork (leaf 59930564993069) (leaf 59930162339885)) (.fork (leaf 69826438324303) (.fork (leaf 69826438324271) (leaf 69826438291535)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 906244043975736062012593651758) (leaf 4211055))) (.fork (.fork (leaf 4334095) (leaf 65428794531939)) (.fork (leaf 64329148555315) (leaf 67627683438643)))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (.fork (leaf 66528305913909) (leaf 921101138278638931019851006004)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4325749)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 39, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377399)) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (.fork (leaf 69827109511223) (leaf 66528440148023)) (.fork (leaf 66528440393817) (leaf 66528440295513)))) (.fork (.fork (.fork (leaf 66528306077785) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (leaf 4260217))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 4391289) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 137997233119347)))) (.fork (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 4268551)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 69827243532351)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826975227967) (leaf 69826975096895)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 4260223)) (.fork (leaf 4325759) (leaf 4358527)))) (.fork (.fork (.fork (leaf 4391295) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (.fork (leaf 70927023611969) (leaf 70926621089889)) (.fork (leaf 70926620958785) (leaf 70926084087873))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (.fork (leaf 4571523) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4473221))) (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 4571525) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 965653078595662189055595044870) (leaf 4407687))) (.fork (.fork (leaf 4456839) (leaf 4473223)) (.fork (leaf 4505991) (leaf 4571527)))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (leaf 88520954880137))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119310501748873) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 95117487743109))) (.fork (.fork (leaf 95118293082253) (leaf 87420906365063)) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 990414902064898750246514917392)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 4424081)) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 101716973527189) (leaf 118208171548823))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)))) (.fork (.fork (.fork (leaf 101717107744919) (leaf 4456855)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903761797273) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4571545)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 122606352326811))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 105014032031887) (leaf 122608365592731))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 88521223381137)) (.fork (leaf 124805644050563) (leaf 124806583574659))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059360903) (leaf 105015642808487)))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 103915460010029) (leaf 95118829920301)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 105015105675311) (leaf 131403384741935)))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 4489647))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506031) (leaf 4555183)) (.fork (leaf 4571567) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 132503030833297)) (.fork (leaf 102816619602099) (leaf 133602945179827)))) (.fork (.fork (.fork (leaf 102816485367859) (leaf 102816619585587)) (.fork (leaf 133602945163315) (leaf 101717107974323))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 105015777091639) (leaf 1084509830362486425114991837238)))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735))) (.fork (.fork (leaf 101717107974297) (leaf 136901614280857)) (.fork (leaf 1089462195056333739223231561784) (leaf 4424121))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 84, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (.fork (leaf 139100905971885) (leaf 105015911309487)) (.fork (leaf 105015642808479) (leaf 1104319288916514748262167855166)))) (.fork (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4407743)) (.fork (leaf 4489663) (leaf 4571583))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 125908377215173)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860)) (.fork (leaf 119311307448517) (leaf 4440517))) (.fork (.fork (leaf 4473285) (leaf 4506053)) (.fork (leaf 4587973) (leaf 118211393167559)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (leaf 119311441666247))) (.fork (.fork (leaf 4456903) (leaf 4587975)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 132506789224649))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (.fork (leaf 4587977) (leaf 131405532684431)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4489679) (.fork (leaf 4538831) (leaf 4587983)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (leaf 132505178546321))) (.fork (.fork (leaf 120410953392339) (leaf 133605092925651)) (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563)))) (.fork (.fork (.fork (leaf 4407763) (leaf 121510330671189)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 4440533) (leaf 4522453)) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163730740281207899548793618518)) (.fork (leaf 4407767) (leaf 119311441764553))) (.fork (.fork (leaf 119311441764505) (leaf 119311441666201)) (.fork (leaf 136903762043033) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 120410684874907) (leaf 139103053766869))) (.fork (.fork (leaf 139103053717661) (leaf 1183547452611514839355532492894)) (.fork (leaf 4407775) (.fork (leaf 4489695) (leaf 4522463)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587999) (leaf 4563499)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 128108474425541)))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (.fork (leaf 132506789404873) (leaf 132506789388489)) (.fork (leaf 136905372803241) (leaf 132507057873069))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 132507191861423) (leaf 1228113899115946189564484649072)))) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 4424177))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 139104664576181) (leaf 134706483601589))) (.fork (.fork (leaf 139104933028021) (leaf 139104664330421)) (.fork (leaf 134705544077493) (leaf 135805995245751)))) (.fork (.fork (.fork (leaf 1242968575382764907675556167798) (leaf 4407799)) (.fork (leaf 4497955) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163835))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 141304224768245))) (.fork (.fork (leaf 141304224768221) (leaf 1257824460501553204927940493436)) (.fork (leaf 4465183) (leaf 4432411)))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224686273)) (.fork (leaf 1267728283084220674326203465856) (leaf 4489729))) (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1302559))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (.fork (leaf 1400875) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2105473)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 98418035154991)) (.fork (leaf 99517546799151) (leaf 117110001541171))) (.fork (.fork (leaf 100617461096501) (leaf 117110135758901)) (.fork (leaf 138000991215671) (leaf 1204235)))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 12214255627) (leaf 13422362635)) (.fork (leaf 13825064971) (leaf 13825564750))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 24 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),(uniqueC h sub rfl (by decide) 24 41 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 1204259) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (.fork (leaf 1204291) (leaf 13422977096)) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16912638076)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (leaf 13422362659))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (.fork (leaf 14362001443) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 109962840309806))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 42 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 138550143057966))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (leaf 113261777895476)))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 138550679928886) (leaf 13422362691)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),⟨(jointC h 26 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 16912449603) (leaf 16913031292)))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (leaf 138551887888456))) (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 138552290541646) (leaf 117661971955796))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩,⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 2433035) (leaf 2433163))) (.fork (.fork (leaf 2465803) (leaf 2482187)) (.fork (leaf 2629643) (leaf 2629771)))) (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (leaf 2744331))) (.fork (.fork (leaf 2891787) (leaf 3088395)) (.fork (leaf 3088523) (.fork (leaf 3137547) (leaf 3285003)))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 1 59 0 (by decide)),⟨(endpointC h 4 0 62 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3350539)) (.fork (leaf 3350667) (leaf 3530763))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3743883) (leaf 4071435)))) (.fork (.fork (.fork (leaf 4071563) (leaf 4169739)) (.fork (leaf 2433171) (leaf 2629779))) (.fork (.fork (leaf 2891923) (leaf 3088531)) (.fork (leaf 3137683) (.fork (leaf 3285139) (leaf 3350675)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 11 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 0 61 1 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 62 0 (by decide)),⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 4071571) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2482211)) (.fork (leaf 2482339) (leaf 2531363)))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331))) (.fork (.fork (leaf 2727971) (leaf 2744355)) (.fork (leaf 2891811) (.fork (leaf 3088419) (leaf 3088547)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 1 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 38 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350563) (leaf 3350691))) (.fork (.fork (leaf 3530787) (leaf 3530915)) (.fork (leaf 3580067) (leaf 3743907)))) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 19932758062) (leaf 21543370798))) (.fork (.fork (leaf 22080241710) (leaf 22348677166)) (.fork (leaf 22482894894) (leaf 23690854446))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 0 11 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 22 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩,⟨(endpointC h 22 0 38 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 27448950830) (leaf 30670176302))) (.fork (.fork (leaf 33354530862) (leaf 19932807220)) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 22482944052) (leaf 23690903604))) (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 28925394996) (.fork (leaf 33354580020) (leaf 19932823606)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 22080307254) (leaf 22348742710))) (.fork (.fork (leaf 22482960438) (leaf 23690919990)) (.fork (leaf 26912145462) (leaf 27449016374)))) (.fork (.fork (.fork (leaf 28925411382) (leaf 30670241846)) (.fork (leaf 33354596406) (leaf 34159902774))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (leaf 2482371))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 38 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2695363))) (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2809923) (leaf 2891843)))) (.fork (.fork (.fork (leaf 3088451) (leaf 3088579)) (.fork (leaf 3285059) (leaf 3285187))) (.fork (.fork (leaf 3350595) (leaf 3350723)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3580099)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 11 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 0 22 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3743811) (leaf 3743939)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 19932971080) (leaf 20738277448)) (.fork (leaf 21543583816) (leaf 22080454728)))) (.fork (.fork (.fork (leaf 22348890184) (leaf 22483107912)) (.fork (leaf 23691067464) (leaf 25301680200))) (.fork (.fork (leaf 26912292936) (leaf 27449163848)) (.fork (leaf 28925558856) (leaf 29462429768))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 35 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 37 0 (by decide)),(endpointC h 35 0 38 0 (by decide))⟩,⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 11 1 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354743880) (leaf 19933020238)) (.fork (leaf 20335673422) (leaf 20738326606))) (.fork (.fork (leaf 20872544334) (leaf 21543632974)) (.fork (leaf 22080503886) (leaf 22348939342)))) (.fork (.fork (.fork (leaf 23691116622) (leaf 25301729358)) (.fork (leaf 26912342094) (leaf 27449213006))) (.fork (.fork (leaf 28925608014) (leaf 29328261198)) (.fork (leaf 29462478926) (.fork (leaf 30670438478) (leaf 31475744846)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 26 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 26 1 (by decide)),⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354793038) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 22080553044))) (.fork (.fork (leaf 22483206228) (leaf 23691165780)) (.fork (leaf 25301778516) (leaf 26912391252)))) (.fork (.fork (.fork (leaf 27449262164) (leaf 30670487636)) (.fork (leaf 33354842196) (leaf 19933085782))) (.fork (.fork (leaf 20335738966) (leaf 21543698518)) (.fork (leaf 22080569430) (.fork (leaf 22483222614) (leaf 26912407638)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 38 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 11 1 (by decide)),(endpointC h 41 0 35 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 22 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 35 0 (by decide)),⟨(endpointC h 42 0 38 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27449278550) (leaf 19933397116)) (.fork (leaf 20201832572) (leaf 20738703484))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22349316220) (leaf 22483533948)))) (.fork (.fork (.fork (leaf 23691493500) (leaf 25302106236)) (.fork (leaf 25704759420) (leaf 26912718972))) (.fork (.fork (leaf 27449589884) (leaf 28925984892)) (.fork (leaf 30670815356) (.fork (leaf 31610339452) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 11 1 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 21 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 42 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (leaf 72020360486915))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 643768717489364360317315907589) (leaf 4276485))) (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 40134925950983)) (.fork (leaf 40134925950981) (.fork (leaf 40134926016521) (leaf 653673446876986924340606976004))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 4260105) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 42334217707533)))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 43433863553039)) (.fork (leaf 25840603750407) (leaf 668530540958528860065840054278))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 61028197326863)) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (.fork (leaf 4309263) (leaf 79716807745551)) (.fork (leaf 46731190509573) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040142859982382211090) (leaf 683387635040034771392100712452)) (.fork (leaf 64327134912533) (leaf 4243733)))) (.fork (.fork (.fork (leaf 4276501) (leaf 4325653)) (.fork (leaf 4342037) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 65426780774423)) (.fork (leaf 4210967) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 34636831121435) (leaf 52228882915351)))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52231030431771)) (.fork (leaf 708149458509379421723259224078) (leaf 4210975))) (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293649) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053)))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 4210983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4309287)) (.fork (leaf 4358439) (leaf 22542605918217))) (.fork (.fork (leaf 57727112241161) (leaf 57727112224777)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 66527500378153) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4358443)) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4227373) (leaf 4309293)) (.fork (leaf 4358445) (leaf 34637770743847)))) (.fork (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 96211495673895) (leaf 96210421866511))) (.fork (.fork (leaf 96214716899367) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (.fork (leaf 4309295) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 35737416605713)) (.fork (leaf 757673105447744466510940487698) (leaf 757673105447744465411428859922))) (.fork (.fork (leaf 4210995) (leaf 4325683)) (.fork (leaf 99513654485043) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)) (.fork (leaf 4243765) (leaf 4276533))) (.fork (.fork (leaf 100609005346855) (leaf 65425170161703)) (.fork (leaf 100609542250535) (leaf 100613300412471)))) (.fork (.fork (.fork (leaf 100613300346919) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4210999)) (.fork (leaf 35737953558581) (leaf 31339772813353))))) (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558569)) (.fork (leaf 66524816023607) (leaf 66524279136297))) (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 66524279119913) (leaf 66524816023593)))) (.fork (.fork (.fork (leaf 70926620696633) (leaf 34638576050203)) (.fork (leaf 67624193450011) (leaf 35738222026797))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (.fork (leaf 35738356244535) (leaf 35738356244527)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216672815)))) (.fork (.fork (.fork (leaf 70927023349823) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734412161093))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877)) (.fork (leaf 4243781) (leaf 4342085))) (.fork (.fork (leaf 4391237) (leaf 43435608825863)) (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070)))) (.fork (.fork (.fork (leaf 44535523123271) (leaf 52232641437767)) (.fork (leaf 4211015) (leaf 4260167))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 50033081294923)) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 51132458688581) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 52232104534087) (leaf 61028197556239)))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 53332689952847) (leaf 69826438225999))))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4309327) (leaf 53331750412365))) (.fork (.fork (leaf 53331750412361) (leaf 53331750412305)) (.fork (leaf 53331750395977) (leaf 62128917192781)))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 62128917192777)) (.fork (leaf 50033618231379) (leaf 836910939368709852820780105746))) (.fork (.fork (leaf 4211027) (leaf 841863304062557166928214392852)) (.fork (leaf 66528305946709) (.fork (leaf 4342101) (leaf 846815668756404478836625424406))))))) (.fork (.fork (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 846815668756404478836625522758) (leaf 4211031))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 53332287332425)))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 66526963769417)) (.fork (leaf 52233044189211) (leaf 67626206978075))) (.fork (.fork (leaf 52232909905947) (leaf 52232909840411)) (.fork (leaf 50033349713947) (leaf 67626072629275))))) (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 53332555767885) (leaf 53332555702301))) (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (.fork (leaf 52232909938767) (leaf 69825364451407)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051105) (leaf 53332690018385)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332689952801)) (.fork (leaf 53332555800609) (leaf 53332287299617))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (leaf 124801482793059))))) (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (leaf 64328209031237))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4309349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (.fork (leaf 66527500754985) (leaf 66527500738601)) (.fork (leaf 66528037642281) (leaf 66527500509225)))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (.fork (leaf 59930564993069) (leaf 59930162339885)) (.fork (leaf 69826438324303) (.fork (leaf 69826438324271) (leaf 69826438291535)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 906244043975736062012593651758) (leaf 4211055))) (.fork (.fork (leaf 4334095) (leaf 65428794531939)) (.fork (leaf 64329148555315) (leaf 67627683438643)))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (.fork (leaf 66528305913909) (leaf 921101138278638931019851006004)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4325749))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377399)) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (.fork (leaf 69827109511223) (leaf 66528440148023)) (.fork (leaf 66528440393817) (leaf 66528440295513)))) (.fork (.fork (.fork (leaf 66528306077785) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 4391289) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 137997233119347)))) (.fork (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 4268551)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 69827243532351))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975227967) (leaf 69826975096895)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 4260223)) (.fork (leaf 4325759) (leaf 4358527)))) (.fork (.fork (.fork (leaf 4391295) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (.fork (leaf 70927023611969) (leaf 70926621089889)) (.fork (leaf 70926620958785) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (.fork (leaf 4571523) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4473221))) (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 4571525) (.fork (leaf 83022725570691) (leaf 91818818592899)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 965653078595662189055595044870) (leaf 4407687))) (.fork (.fork (leaf 4456839) (leaf 4473223)) (.fork (leaf 4505991) (leaf 4571527)))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (leaf 88520954880137))))) (.fork (.fork (.fork (.fork (leaf 119310501748873) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 95117487743109))) (.fork (.fork (leaf 95118293082253) (leaf 87420906365063)) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 990414902064898750246514917392))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 4424081)) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 101716973527189) (leaf 118208171548823))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)))) (.fork (.fork (.fork (leaf 101717107744919) (leaf 4456855)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903761797273) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4571545)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 122606352326811))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 105014032031887) (leaf 122608365592731))))) (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 88521223381137)) (.fork (leaf 124805644050563) (leaf 124806583574659))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059360903) (leaf 105015642808487)))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 103915460010029) (leaf 95118829920301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 105015105675311) (leaf 131403384741935)))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 4489647))))) (.fork (.fork (.fork (.fork (leaf 4506031) (leaf 4555183)) (.fork (leaf 4571567) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 132503030833297)) (.fork (leaf 102816619602099) (leaf 133602945179827)))) (.fork (.fork (.fork (leaf 102816485367859) (leaf 102816619585587)) (.fork (leaf 133602945163315) (leaf 101717107974323))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 105015777091639) (leaf 1084509830362486425114991837238)))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735))) (.fork (.fork (leaf 101717107974297) (leaf 136901614280857)) (.fork (leaf 1089462195056333739223231561784) (leaf 4424121))))) (.fork (.fork (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (.fork (leaf 139100905971885) (leaf 105015911309487)) (.fork (leaf 105015642808479) (leaf 1104319288916514748262167855166)))) (.fork (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4407743)) (.fork (leaf 4489663) (leaf 4571583))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 125908377215173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860)) (.fork (leaf 119311307448517) (leaf 4440517))) (.fork (.fork (leaf 4473285) (leaf 4506053)) (.fork (leaf 4587973) (leaf 118211393167559)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (leaf 119311441666247))) (.fork (.fork (leaf 4456903) (leaf 4587975)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 132506789224649))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (.fork (leaf 4587977) (leaf 131405532684431)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4489679) (.fork (leaf 4538831) (leaf 4587983))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (leaf 132505178546321))) (.fork (.fork (leaf 120410953392339) (leaf 133605092925651)) (.fork (leaf 1153833264669796396540917596242) (leaf 119311441764563)))) (.fork (.fork (.fork (leaf 4407763) (leaf 121510330671189)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 4440533) (leaf 4522453)) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))))) (.fork (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163730740281207899548793618518)) (.fork (leaf 4407767) (leaf 119311441764553))) (.fork (.fork (leaf 119311441764505) (leaf 119311441666201)) (.fork (leaf 136903762043033) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 120410684874907) (leaf 139103053766869))) (.fork (.fork (leaf 139103053717661) (leaf 1183547452611514839355532492894)) (.fork (leaf 4407775) (.fork (leaf 4489695) (leaf 4522463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587999) (leaf 4563499)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 128108474425541)))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (.fork (leaf 132506789404873) (leaf 132506789388489)) (.fork (leaf 136905372803241) (leaf 132507057873069))))) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 132507191861423) (leaf 1228113899115946189564484649072)))) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 4424177))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 139104664576181) (leaf 134706483601589))) (.fork (.fork (leaf 139104933028021) (leaf 139104664330421)) (.fork (leaf 134705544077493) (leaf 135805995245751)))) (.fork (.fork (.fork (leaf 1242968575382764907675556167798) (leaf 4407799)) (.fork (leaf 4497955) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163835))))) (.fork (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 141304224768245))) (.fork (.fork (leaf 141304224768221) (leaf 1257824460501553204927940493436)) (.fork (leaf 4465183) (leaf 4432411)))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224686273)) (.fork (leaf 1267728283084220674326203465856) (leaf 4489729))) (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1302559))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (.fork (leaf 1400875) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2105473)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 98418035154991)) (.fork (leaf 99517546799151) (leaf 117110001541171))) (.fork (.fork (leaf 100617461096501) (leaf 117110135758901)) (.fork (leaf 138000991215671) (leaf 1204235)))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 12214255627) (leaf 13422362635)) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 1204259) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (.fork (leaf 1204291) (leaf 13422977096)) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16912638076)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (leaf 13422362659))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (.fork (leaf 14362001443) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 138550143057966))) (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (leaf 113261777895476)))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 138550679928886) (leaf 13422362691)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 16912449603) (leaf 16913031292)))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (leaf 138551887888456))) (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 138552290541646) (leaf 117661971955796))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 2433035) (leaf 2433163))) (.fork (.fork (leaf 2465803) (leaf 2482187)) (.fork (leaf 2629643) (leaf 2629771)))) (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (leaf 2744331))) (.fork (.fork (leaf 2891787) (leaf 3088395)) (.fork (leaf 3088523) (.fork (leaf 3137547) (leaf 3285003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3350539)) (.fork (leaf 3350667) (leaf 3530763))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3743883) (leaf 4071435)))) (.fork (.fork (.fork (leaf 4071563) (leaf 4169739)) (.fork (leaf 2433171) (leaf 2629779))) (.fork (.fork (leaf 2891923) (leaf 3088531)) (.fork (leaf 3137683) (.fork (leaf 3285139) (leaf 3350675)))))) (.fork (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 4071571) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2482211)) (.fork (leaf 2482339) (leaf 2531363)))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331))) (.fork (.fork (leaf 2727971) (leaf 2744355)) (.fork (leaf 2891811) (.fork (leaf 3088419) (leaf 3088547))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350563) (leaf 3350691))) (.fork (.fork (leaf 3530787) (leaf 3530915)) (.fork (leaf 3580067) (leaf 3743907)))) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 19932758062) (leaf 21543370798))) (.fork (.fork (leaf 22080241710) (leaf 22348677166)) (.fork (leaf 22482894894) (leaf 23690854446))))) (.fork (.fork (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 27448950830) (leaf 30670176302))) (.fork (.fork (leaf 33354530862) (leaf 19932807220)) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 22482944052) (leaf 23690903604))) (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 28925394996) (.fork (leaf 33354580020) (leaf 19932823606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 22080307254) (leaf 22348742710))) (.fork (.fork (leaf 22482960438) (leaf 23690919990)) (.fork (leaf 26912145462) (leaf 27449016374)))) (.fork (.fork (.fork (leaf 28925411382) (leaf 30670241846)) (.fork (leaf 33354596406) (leaf 34159902774))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (leaf 2482371))))) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2695363))) (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2809923) (leaf 2891843)))) (.fork (.fork (.fork (leaf 3088451) (leaf 3088579)) (.fork (leaf 3285059) (leaf 3285187))) (.fork (.fork (leaf 3350595) (leaf 3350723)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3580099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3743811) (leaf 3743939)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 19932971080) (leaf 20738277448)) (.fork (leaf 21543583816) (leaf 22080454728)))) (.fork (.fork (.fork (leaf 22348890184) (leaf 22483107912)) (.fork (leaf 23691067464) (leaf 25301680200))) (.fork (.fork (leaf 26912292936) (leaf 27449163848)) (.fork (leaf 28925558856) (leaf 29462429768))))) (.fork (.fork (.fork (.fork (leaf 33354743880) (leaf 19933020238)) (.fork (leaf 20335673422) (leaf 20738326606))) (.fork (.fork (leaf 20872544334) (leaf 21543632974)) (.fork (leaf 22080503886) (leaf 22348939342)))) (.fork (.fork (.fork (leaf 23691116622) (leaf 25301729358)) (.fork (leaf 26912342094) (leaf 27449213006))) (.fork (.fork (leaf 28925608014) (leaf 29328261198)) (.fork (leaf 29462478926) (.fork (leaf 30670438478) (leaf 31475744846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354793038) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 22080553044))) (.fork (.fork (leaf 22483206228) (leaf 23691165780)) (.fork (leaf 25301778516) (leaf 26912391252)))) (.fork (.fork (.fork (leaf 27449262164) (leaf 30670487636)) (.fork (leaf 33354842196) (leaf 19933085782))) (.fork (.fork (leaf 20335738966) (leaf 21543698518)) (.fork (leaf 22080569430) (.fork (leaf 22483222614) (leaf 26912407638)))))) (.fork (.fork (.fork (.fork (leaf 27449278550) (leaf 19933397116)) (.fork (leaf 20201832572) (leaf 20738703484))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22349316220) (leaf 22483533948)))) (.fork (.fork (.fork (leaf 23691493500) (leaf 25302106236)) (.fork (leaf 25704759420) (leaf 26912718972))) (.fork (.fork (leaf 27449589884) (leaf 28925984892)) (.fork (leaf 30670815356) (.fork (leaf 31610339452) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [31584645172782617628673,43893531317140859200334999466348547,249914984625695158228834904699001540621,26611551472501694385986224773140495,43567507215594198805125342282715158,42512821916204311943080085215842327,32886730854116157514563312765433374896712696565787,249914984625695158228618696732784168989,43567269502090665129625028923592740,196739373710084838569004015051107209254,142012026921,3169205089899514502266808700970,140940972076,145237708845,337644682622678749505226878858565652530,271179793743935201530920368754601496627,233962301564954217193286210091148644404,42269670743487100654289191162679350,2951377208353343733151826251831,139865002042,212692057483959033993285391561339703355,140938743869,146311647296,146312695873,142011240514,42918648374063510722972253082226756,3288099320137791868688260272197,3288099321908733349556975439942,30506011848043778176203174583111752,3268289863133344097525284802633,304675872088281061843701834,303083537579696611855188474320744878155,249914984615784383621548223609961156685,249914984615784381850534671952799076431,212692057929625910616795628322530791604,233962301564954213651349200758264303797,206045106109543777467506054760994902214,1644360053834124851057981014944967000494293,196739374185455023761037313553412002007,2177964678688214697677821434983189379027366,26936109646286007343011323707789735,43162096766047774152942870219264424,751328401830199965595201289394025873053751355124289980,43242750948432238402841872903016894,253903155380969617994779996593158066624,1807715528375983369304425462182405211591107,285803329997958015855437189731939979741,271180037251692689122488069898568995294,271179793743935201531046476141237637599,7449852465798670342637306469201809463806959865403017142093005312578431840466541957746208572645241176916595168,918364797547650469641983623226685179135158324084663100260365461363463829014562234890028658756890688328161,864610923735383156652058043900351370715253604642609159018282831012583944415340207996890782743976961216994,8550731801747878421123419012454998645317306524056033928247282137972819631952868416139982705274005842840097251,3723878398533908730527130325478,265862476172014914599720371986606068199,329669314529127012267078777397937967592,212690516010896621932307325074059301355,171958012632758740650911251895864832320472480673461751843133189252177161256443709255246078098114850335437539415537138321445720557,138792767982,2911758290802637286683556647407,2341300877963929563555027474510490168103408,25962752089563983969351706162401779,289791500535351403257753963260164870645,2562374064814429590864647208092570770379402674371609737348729101351250499909209975289836797768127278828735467673652138487,271179956122054270383555546618413191672,271179956122054274810828167504234025465,25962682735907564155164629111149051,2221506200552036980309000792616955120718332,312789652215115719606213251474315460185209033457425561368244123128251696534351979206557612864291635824405510346609150,289791500822561956476607493682885169663]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2628253903139298708936082919252951026915291274034604664099633269502781894958777446720409940977020987931842574736311424153844307585746179600821693803440744066086775897258593673503695596556078747504269352205446727259597019280709911592451445195300824274373923712169974873614535931112436776390685656460816723084410432123463365618338028190526702194314909470064016688723219181418156779007240419337776559111054266242837551092197698578656376058677063719492977711842814393967332111293818721160673416406258267705671052685417267343473515743384320523945647445672328432899474055304354711261904558239174239459695515198305524555484313899628762594003028828267507218838790482266669115631607359236622992232062568088516568180714076007861587428454101089157343452146713981176975952264699208716497990850043322699806915066753987103141255327362487929532458154196871986880305684448962323093090695458959243704858440641401083179641370969892241013206066355604747390700720295800405335676726930413747302168837059882849782711617673022824483193608552071561051738480480315823494860167704745176620882155898964032041192729934737404627322442033823178176044520344963476554294095987890840776110914687960695421112829074883953020909564894024258199047038432822422968764296707572148551368432228327046722337757590552123395398205351782172582419604126158762369859139934760221414043654237793703327582182498452961064965919416420574054864946676971120074723841961394117332759495167978656204377984401346903058854701560964511919031939771683046293712765836771289238336314611815378364111139345968154737834709762408695653997785198924570375101916446658491196029891379017206687632395628565758138892679648232570858169266644993084745282474104107179840180389552185518533945267342652540643165657281455805892505931029862442251273110512147973732939645697450246985137933612166578656684791821749809274660990324077820980696957488292751451994845554315003230933890168790065717222632688057172275057710691218522931811098857762554121240570579201848599665662336657920379025435997827669387890504664072198559679057845452844455683697330836473518973070799567864867253332323887818539626361431089452946892724594937964779750169233627852783241187470644753289934613412997070384585341690796786347544945065566811415081282832975553336429232502532684516394625893460838824899038737465828111709136313401204625638408579012014497419731166630341930316087182857010266428766507067947829259085919849961559097207132765847297656201479249227942057547496685646194834858657601298870378264847957479006605083077710027146527217685162926050462743529906675363720081892426086831058666151821485633202500265302369191603200179395479306233245877508676723159711031408141811364080769030409624065619440943144182000911831975467064078445321784288468779246239109458255111729040042283277932393635964535196604730105212086585909356016975564887687629967801895794606555041351089760325631972904588564657697472044779697780227344895333053612727062169378665089073194928935541596395507403308539699685073376365169329382792347055818763988004219823784704872103793507087646075917269676471323131541926820626329119807740109824284698894579851667631091027489387061997077704678056598752042423761942982204603513253264886105116462)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25962752089563983807211123655053826,122047429718497046194311240301905140033911867412999,42594189297145527381072347183256073,4912455596463820795857493037580,2753282619418823563321563877904,1644360053834124851059899494347431228150289,41945152189828673927506035142103570,38133366589275718217158620500136474,2733473160643470340087429075490,1229689316710365242972921135633007788049081820691857033206981054469682019417706442093973814147248921088550,233962301564954213651421278145123488296,2373977959347879584934389398718513078211116,35537218114064400044272287634625070,2674044785497858175912212894255,904031575804392245143645056591249485087655456158093873,253903155380969617994779963607809233458,24502874109260193320881697697501748,265862475864968302991017218532130722360,24015571422417713554258430401974843,26936099741556029352577140663915071,30506011848043777960030392468935233,253903155380969617994779963608614539846,30506011848043778158188776342065737,25962752096817538833002882751959628,42837340469862738669863241236419154,5268800961895575607762986799700,43486615319706200879726026239840854,1227449571968187450698910657945130489515945402703044736076563957296467107237424445352589752828372470305371,1236408550936898667541140427067404266628431984691983334216163913700322274722145089134113262801458898768476,45434994447018386152554990564086366,138791064159,138791326304,138792374881,138791195234,138790015587,138790277732,138790802022,138791850599,138791981672,138792112745,138792243818,138793161323,138793685612,41944676733798531495709248820712045,41944914447302065171209562179834478,139863954031,139865526896,139865789041,139867099763,42269195287456958222492404841288308,42269433000960491897992718200410741,145239020150,145236660856,145237971577,145238233722,145238758011,145238889084,145239282301,145240068734,1211771358772942809288461597388460233824108656713979836927781141661971684448265154530926794201076064162431,1211771358772942821225008561981151379569093884222402189332264033589720564139163318734923610375471220494976,146312172162,1220730337741654026130691366510734010936595238702918435067381098065826851932985798312450304174162492625540,140937695878,140938351239,140939399816,142012093065,142012289674,142013141643,142013338252,42918232394773811676058716882440846,42918707850803954107855503203832463,143087669904,143086883473,143085179539,143086752404,143087014549,143087276694,43242988661935772078342186262139543,144160363160,147384472217,147385389722,147386045083,147385914012,148457951903,148461097632,148459786913,148458934946,148459655843,1238648295679076459815150904755281565161568402680795631346581010873537186902427085875497324120335349551782,149531693735,149533725353,150605697706,150605435563,150606418604,150606942895,1256566253616498893499610442999829119386541566658672827625780923681247521871868373438544344066508206478000,42594367514562262008261894023058098,43243404621879115461828206064210611,41945587930209488362755018442871476,41863963074673623860926996015354549,43162037289307330768059620097659574,8762595218031459531729805416698551,167492788613715547790515867301322298040,42270799756893072633023721590887097,42919836864209926086590033632039610,44217594224227918884573400583508667,44542112777886345611356556604084924,44866631331544772338139712624661181,45191149885203199064922868645237438,45515668438861625791706024665813695,44136484395272087592125245222490816,43893095480028267547037878207058625,44542132587345121000604190248211138,44866651141003547727387346268787395,45515688248320401180953658309939908,44218069680258061298283212308615877,25963197756440607443559670334100166,909405818578939250810218074853736506812373030444704240978150062570609355525700922576441476152982467875527,26936753373896771997326899487871688,26936753373896771997313700248064714,26936753373896771997326893313594059,32291636424574613711617968346075852,3169281252668908119266956415693,3169281252668872081673844429518,2614616409171798506208734876367,4417277155666058993050818908880,4417277155666058993048671425233,3723878398533908730527935632082,3723878398533872701730916668115,3723878398533908756916214698708,5070913132336882697304813867733,3723878398533908756920510714582,3624823851102008771389601288919,4516285764802221305012859179736,4516285765982939033117443494617,4516285765982939033116906623706,3307908780684068547398021354203,3307889435804919377075756274396,3307908780684086572792720855773,4357848780225334956892926251743,3723878398533908756920509666016,2931567749578026538715247284961,2931509719957967308410813944546,3248480404358026903089242706659,3248480404358026903088705835748,2753243933792595895187973280485,216680227991626146631373964474400740070,3347527697054273456135469601511,4516285765982812925730270483176,4575694797429831507103957062377,4516266421989107470946063880938,3288099321908733349558586053356,3288099321908679299764377228013,4575714142308998702819847901934,4912455596463820795851050586863,4912437462133768681051288769264,4734189810446059357422129976050,3684259480983130226464554357491,2733473164185317266431576445684,3169281252668908119269104423669,3307908780684086572791647113974,3307908780684086572792722690807,2674006099871630507778622296824,2931567749578026538715785073402,2931567748397308810611199841020,3248480404358026903089244672765,3248461060364195340917863092990,3248480404357900795702069695231,4496476307207549781085215986432,4476666848432160529054062220033,28559851264043388645279596993843970,24014927634359034497631122274652931,220665883688486002845391156710414390020,40242836246231324739633639013782277,3307929330356966659838521578246,220668399459958907385740074008964403975,2931530272877618485211369181960,30506011848043778176238358955201290,36997502145959059064354061806736139,30506001937269170889557269914817292,25962752096817538851015082238055182,233962301555043439782256570371100021519,28559851265248772581947881634042640,312789652215088842668906620254553600229980641710148242109847960139459532316897717213621727715473185032679743926932241,30506011848043777960030395153748755,4549711394572603867728902718383357571207631637,999812544253998590460794385441513639343217746919920406,26936753373896771997313703469290264,3211666669366701461346791100682493295813825306,2341300877963929563555027906856054395671323,233962301564954213651403246153889747741,265862394982955378107340423002442961694,285803330275256584802972368094839116577,30506011840787713996911619969028901,30506011840787714159041206554366758,36997244631460116396829827500610343,372203474579307724337596985681841820457,5229208650011284809538661389098,212690516020761455292052988652118086444,353584951541336113086410922290035364654,30506011840787713996916018015605551,82372746418955623600564855718515542041033614257330252994550990708921085242904773801029326004445007965386732311344,233962301564954213651421258353375974196,1229689316710365246455458748486000841754050165529292459857523085078859531475458976653410913573828632351541,10055266896845168904709927821352824489099557084113782350165183200108003796609155186100871807674521254323393335,26936109645077966967116631443379000,233962301564954217193286221088143971130,312789652288521118708263581580396777578315543610089317602745836263225867913187401162053434833778417111473064891224892,233962301564917945138872997732151694143,25962752096817538851017283140588352,26936109651121710621469840138179394,25963197796344456703911975334613827,200727544564406592507241439458740343621,3288206923538307164594506208070,30994037667163149499325408216027975,24015403015424558907461287151801160,4728248030571272513877362856824835262816523082,26286993318060046824709804441834316,34888101768912445249923409650324301,265862475865002155865607695309296112462,265862475865002153651944363268621472591,24015403003335005581424214561461073,3288099320875715681430851162963,43486476661956663344217073532375892,312789652325217097110984164704939326774293680944340250908824670688527618512626666376763683346698538837648412430668630,212690516010896621932289288684243522391,265862476172013705378482625205320029016,2931567749430452586125570872158,196739779833653141571135832632496231264,285803329839493228493781202322612228961,24015571422418008684149211246236515,10073614882491312123407549783611151930870527225156225442163914793043940589058941263359057980040338081128223588,30506011840789780032247875438809957,36997412993724048735567014504174439,30506011848043777833923005833188200,233962301564946960096377471987784618857,45191318289781158529746954191278955,20990968338959807208360949363366045911750500365004621435410883635554849413994955563182924039488684461939554403478962325001069,30506011840789780518643240049316718,26449272401930183902095359579624304,25962752021863252519134941309997938,212690516020836418285482280756957942643,1742442458414731581779862038066639269794681,218001099495982104173155836724024447866,2931567750906282192812317610875,265862475864986437616253205729169937277,1742442458415276322546730454003616658527106,1742442458415276285070030045950112242635655,38875111319332704680606532788704320713403996786970455017035030786642088845,3723877189607836898926196953998,26449272401930183902095358774317967,312789652215115723160762730594606134181581954496262450615981611542322776509057711605569063680230286473085884980892561,311059148824482734066436835715903525778,1030085803425866628615685378965,52093929536524157817753,1211811549938952337946899267423904695997260657743047808749064724845310445912711180621685501803129538188186,138253991962742876746046859520825103260,150108559168745757198842912064576146002085183263480745593473007861117709233993932531033275811097580446,14274088589428934525289160130143254015496197025,86177518498,2562372830946227975014099022872003903137976809972133010607607432692574206095318140821394232937912848491383925842011853731,234617179610039283159018800368784085928,109803246505,153389435255920276542499683544340091768568326628230331590746550701557534914435925011283577118985917355,354245183993966258135752028319805182893,196739779833637423912077283177338770350,289791500574969112473386983034631885744,289791500535351403996074101564446774194,10055266893563391596127963333278583895703243078854731261448871463981004138696648414857270218807271962452267956,2024940095210912521040762085552673983954053153362883857864581698846183952090136536233434780599,3307889435804919377075757355961,285803329829580036330057194135986017211,36997502145959058812132676432303036,121319087369427989526499044688662689905019254313918,25962752096817538851017280993006528,212686865177196978851373818865549480897,200727463880430218673145489740817437635,40729594281769365617581106336043972,30506011840789780536655439535543237,3169205089899388377286107468743,27098557110553816461373319265326025,291120891374731728695160988175095665610,24016086405474498940258565040116684,372203474579310141894088338353777873870,24015403015424706445376282910921679,371650791268857907413171533655156814910073048926968667462024669275838645545367937560466818722169886732861204708329024072886358996,1287202962679106736687261877917840783126101621098419161,25962752021862366931282223063634908,212690516020836410021160769758677701597,3723878398533908730527935534047,24015571421209230582608956893565921,24015095995414188626730668753359842,4152127990820226573958276153550868164364326363594021326639509989856228,25962742186043669632272908510729189,289792230989307687936742755783931466726,3049098175319011596558681878342269865628647,1043790503143051566570876364030544097589496315059155833138243740819076487117298558243394048492306515989480,350936555684355638941192705867319153642,26936099727048771907200412662764524,24502874167286566609022247913329646,212690516020836410021178788556307436527,22124680539817591831485038769703506774580433904,25962752096817538760938691644265458,36997412994933269685059215350305779,212690516010925636152086164764332397556,3307908780684068547398826660854,171958921685594815260464452673850384823801036992881120784301474184787157324109479266221130870708540655449308482756714603269428215,36997502145959058920225662143009785,233962301564917944991317048532981879803,455767690506018993347859454,220660610242190476886619678899851105279]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 239460412952168827874447799577551618542957119713727797706393022192795024465467704323942159450455767290939265623441340581849769945337411386394481591153203681370265914852334514053989450151603632162094080126139481785878484394626676953185127954684777096247722338519830032357872556317444341658966355273006144611151658425948081936158900943416689507083149990780216035789894833448202049413535528587832077214087049883233737310467960534497715295516907848711010528475145325444404285869771603759924560429413686094951420562575247213216699148592979082847182068496284524277287820643107551739960348022449457782910673928013030625751246065372299025804783326230231675416375014459706572343363806262774170982995672387067863261862980852644326556497957359002812852877499480372636092019067561865798473106191677705581522263905548325923315120575867836028032481246498214454115931487518222914643033907292256385459209035714616617329948353172139945387906061193665148922959612834178437899696717630462044528160093248888695955281040472081147097033976479706671550103909927787537722648955500000601045919264202998208812090805942295856136018796085277852001706238047638210768202983724134993764889585830052869090342115092898723565786458150283056293961967979089578029937940560507645721930026327559935883217976020705680049430322137062902110884451754955501524931830386834968214346002732577994861785792473328654597850495738943485267339571939663111795819251476984473024800927250801638119273516195548787195417422893141050472535121821463212368022881022579321409140062203204367538153071157163254694945329657919588082903497440474941699563311939451084845781137747309761577757701554308634612026598285303673555579843890663293183829956441240548995828479866616625164899959994602257841652378344185893584678479260645391197234514555207966184754963542719056205520449121210329676047150069183375615562393301333717890231536490203519761759275891947181764828248834524977948659792185262397823532200685098357733865322187759504913235391389470227392885814178523821282499965510021709560055936358779287502399944422566777068093802808533434672935581762349587047332957126433805774167567295527288723878815719736039728160360227316121343146395950507255757322890570794303150737970125590632695141696252795191151832260223206540729371941881182925722519149566848417198461562446819996139423956570971547144864807103942179520418600042963289232223422995423981970077583349481238565079505519892520204855885303513519208970110420316996862679732951697355026864386494254952009071297208294487659380133389139506290407918815917697564674382785200782191400330066260780412504754537683210130441458281597098675007121230398170885321461020269235078087136003580587906526158238352865535780506992990108550581631534927209040346366773063309394185694765624202791316854630105202773850392251826773703432154388787086238985418480602789136349376048021543496559513857571179719490586292778447050778712596938550602037883568779707367276008404274334354527483493170699402453097451207495895305359286404069078572558141321451243266290208484961519515286084018770214492167440836218007591890902228306571638171214234849329042166651027637951416322996091086930455513608937166483459776272275769753939190048914949753505785039404216875636542246960705316307982320172626653939346616259813151510117070696614776779201955617051307109075094797571027068926950196906734782261004504240194938564730021583175196481997995407491532067628658011953289634610081689458187793738580136003975127927504739292451877173652218746414649432700800841382606618323541766522150464612423376963495068260541822010899841132358913787877760419183364010273322183804719579868142448835819548902851698772918860603361837193182764194203299661412422785737377732332918234526457114329725484870565874840790812140765710271692438515878910062703500554257445592256600200811307231812217864305162670526570598581973622319625940449440021917472903820071652522944939944393185578692785457267494978076577192929372696594374355581663656500913258134704337360929833304021295633623033398628815389709607097216461215223519628692317984395276426727369234934209244807815024442724260273128662986825791432481077186834816458945680523859306660265257634285727344315284540740904975541624584570650882917591443265909327446733686740379401213577050682121706918279927403498425587941215134010407157842460411828039082198067769856204506507904326)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1756051346334760338654199884264459159373243445337629787926564171993155999285722706617288463367,1756051346334760338654199884264459761950478140087455716520819367270553345838304569552464352268,233962301564954213651421278145392120848,3723877189607710771739761480722,4912455596463820795849171538964,30994037522091017587401644041540634,253903155390880393487528398838243988509,24015571418791378817263514471896099,110356576607101798486824804139141376371162039456806,312388539307321819456145146676601623591,289792230989302851790598324310127547436,30506011840787713996911622384948274,265862394982954168886372903193915429942,265865153450081387399248813215248290873,34888101777375073651259213396513850,2341300877396022094652780702639967132095547,265862475835275876673440246468148991037,33103031854804450847390472539378752,33103021987555305858152680596968514,271179956003212031039557772898600752195,212690516010925636151978058582066205764,30505942510100885079679265815663685,371194017811463799679006100357000802269919720255886411,285803573386873259675482277098955412556,25962762000337853134059480454009933,35537218121317955232211248051065935,124973288054790075676879760345791534380006599234642,28559851265248772599962280142050388,30506011848043777960030401059361877,30506001937267399876005604162311258,30506011848043777960023795399169115,83125069011204160929424577953763847247737600955075410705232924394385666568823449805954838187564400289576571212899,18457473107958790798787350193561640892395753767526511969641992220394373967851439891021349607543912,271180037271470711399096520520044909673,271180037271470711399096540311254209642,1238648295679076459815150904755281565161573339997985656951510321995533372229392145238071521403231688299637,247185070216175842534379237687316611231600582037519445996678386044895938855623101696283766,21905774882800077508576728058008695,203386325559850936588259100740848555128,23853123972658047252902510973785209,21905457970150020451226353882207354,203386325559850936588295129537867519099,36835133924361464179372770690438268,26936753379942138965160792841163903,25963197755239945819331059543708802,3169281252668745956693143196803,23853846944154740722340325673243780,25962752096817538851015081432749189,3723877189607836879129082041478,5239102497590665219607001961607,5199430377267353556949168985224,5437272044353652465894066197641,5476886125610784634690838172810,5387754442782237254898101228683,5397655544949697129464526443660,5556111869978225804651614344333,5120233650661538181613068162191,5358043881839388128300522247313,5556114288125048972284382123154,5476883707463961467058070394004,5278658539781617894542712935574,24502874092334789106400322591855767,2931588308253061875310080955545,197398795817199366765743537970797974682,312789652325223819079541130996816303191916688856489065523131860240002237685480443458964861140281159740049122236929179,2562374064814429590864373701582769276336575367067887558202342654754053820304101150319914577657558454312435564117028344991,38182330592665493549897794262036881613962640929719537428561570248684834262085156067665091260448371446091004089504,4745496987223230551831852147058632899585438912133537186386656543184037,1780495778050774171689421232525371697305861066061621022934197857385408574882882747091489232038,55635704398676391728295,26773830569670458164952863059580073,8762595218031459423623622881809578,43162017529416284924488251405866155,3169280052007283877461758481580,3723877189608053071708310246573,4728297049178066305686955455784187424462181550,1742442454764274234044086929946928127186096,14274088619337862673033919497624092194050938033,10147006838202994379186520430909041332680886290259559861300023337249342110915525587547197777526474804163613874,26936991156309077120605513596703923,43243434330021911487787169801671863,12947576001769175583479550291934109227146554132422138860728,350926495242691863256592653627729188026,3169280043742926342063968490688,24989711405600417246976269611570372,26936109651122596065189777316910277,30506011840789337598651277476893898,212690515951490011878973037893922067664,10385623761770341198625959405950163,271179956122054274810954279288916677851,2177945404801116451703865372547618703938782,2896563935017990779398043879188531699061983,36672854840491326939714692990801120,26936753379942138965162995085645025,38182330601626933743119287174876952443273447160615952320183452325556121888921326505988641514285980665703817123042,2177945402042579981707936028535229224817893,303081509101033622453000683732127028454,30506011848043778176238358954808552,30507051718886589249097822279210218,4516285765540217175348414256365,9926830971067947493696051306014672470616330845607018800227221939705263607564503370081577597312000846817498350,9809162813379557668365207738423880430771185112591521813743,26936436480592036955133001238615280,364890367446768142612498218911770252531,221990000487334192777142299830012450036,3169272794910591327533938545910,116933333969616434252208668891460359412122296521975,271179956122074826550266030353585804538,23853123972658047252902511779091707,271180036964486969098570148354213025020,271179956122054274811332581657615799549,2341268975356205881830385299460412090520834,343615416905822228274264701989685368067,40242687687381390649757184340432133,11329720546860989221661848876446249963960145160,2880230381405864966150314588733096420513033,4516285765835365080527230211339,354247131343001714000621606652441072909,25962742186043669650285107191518480,271180037251692689122488069902330762515,26611551483382469574447648922146068,1921986594551649649267268345641602916652311,24015403003334267657609265698477336,44707944967664724513887933605512583303218615576955905527562211106462526031885197488653554965510926844000220768113745071281435,20991079307323435338667009137594556273966782772308491541998811059604627927501657645751564360223477026093739414712724844811550,135891429457656181147519665727067850504362973918933832803023664601717503722151572840693635295960208675,68704889768535201986064597818635665707381624148831894268646692,2373971310124390039708249346692825772102951,44715231907040337171754,3733735970368301969457898132780,1229689316710365246455458748486000841754050165529292459857523085078859531475458976653410913573828632352046,167499928754838755050949580065713984817,111831671485043049979422141228774015485478110179108496002340187931208020730958437685234990348706616627,36997254528935653899748888864331060,10055266896845168896553326324756204571323753259032419240540763248151336265323682700019263570924265197680039222,204715715834702797636837746145348457784,20990968338959807208363189928694339755921966916858462097593518604365420210095075327965911611631722832390300167968287518463289,47371563053654512604476,2941454345225658593522458629438,117293223019939310667490138593108784160215018870079,30506011848043778176200983613019456,87987705036732405075616722197387228625768682339287801393222981,6154885262410789754812506545413178521960051613177848862024,271179956003210821818590253090073220427,33103031854804450847416890883315020,2248360270018290800717692245327,167497332071614554076065851949775328593,33103031852386599208192030580413780,1023632800430007255601636445820710914461890434946269275996182057181013167269131635118933084766261066437974,38182330592662212239856765167792187528073808883391463154046661409160783875158913976532760135849075390989006378332,353584464723875827563219733036420633950,3179084428597937832759425865055,30587587144872526675991032836920673,8438462922218652144573797151905123,464243068052101470245411597433435943193011492645200505871972589868522554416485142069381101793607321968047140733293926,426767639664309891006305647,1677031144117637725396971433747280679769456,92082319906666284849976046644115955621891485734258,28559851264043388645290593989170550,167497332031996843532411393868174726520,1592496034794554051783409808401110114835668972166255994,8438462922218652144573797151905150,2416733410593332912086616511871,2297891170954313393351990285696,3169281252668854067275066938753,135891429457656180540354119275925287640284282133038427098010384126109166458458608055323384334294029698,3288099322646693184499247093123,3723877189608053087095567914372,5358054767337447548324912797061,34888131550802225155689387042215302,25962752089563983933305315077920135,2896598495838287357994034758253653700908425,84326733820939132867348567357255304624603438675881719956046793678554626853009324740710329130357295422097751905674,4549891071638355204385110300131858758770988428,1053712003611705592291315170503120633263531596153525646,110356576607101798487468609123372257463435822110095,1666421763376042950858388273974446520286978836016328592898573992221563222096135891545218979216,16876707997218406375844691342529937,16876708003264511321536722106848658,5397709956205057776161970886035,74707103401901340188792474512307260110531696087990437839104646790643256252060786619877319946747652221466556077460,4549891071638355204385111628441567045143860629,14604483842678171126063670352778648,132936836273674966726979666517144114585,271179956122053065589860647695706494364,33103021987555305858137282870777245,28559851264043388645262002928752031,1125543340671128423985212530465956086749541596939687329,25962742186043669632255315518952867,8028758316631221398439829035508165547103720870,9456006026617632002532508992797327201161811369,1393956766192847470591459408350353941796267,220665883638975654828929671084488693164,1676260544721728074391595157166590254937294052482651565,27098557087582602557198080070325678,43243127347495326209808013375739311,1372162077331204079098363712612887889188273,167497494330895010509609956180260984243,271844407573464186166708255270979114421,30506011840787713996916020431525302,25151990502776707549752960349836729,136925250427841938644420574668698064315,25962742186043669560208717403035068,8762912169371864912962428359251390,1365044000939076516165605926771487138382354615026226623,36997412993724048735553802916304320,5013508842032024292211927295331213044560724941211631338072277706904571159395703319757102941640213892487351312612853913029,993845963730354090201972629828691740098415605212878279,27098557126268228784850818619086280,8032388858218151860399957738624458,1257866775377427699580484556237,36541956938209240966662420811063165305217582470606,37484279964356260222626800415053264,1069699889406013868998261839315,8385599901122619527528633664438310705881065674779305845943461163710696340369356884635559821018562632595117531,1211837796947649734091266695428784065227037370846544907697073042282784536520480158804794481469262999426524,43893095500583696027479491173651933,36672904358092898354925688955770334,50623771740641599136920197374483748361166103620326295398520291,141579090401137039014514891049058801126,2902012438381806820879504223724781080745447,107070094093786744646081890695130835763606978691061906827187689,128626952999588363535025632936630347485101756388843,32535282878502091715278802390816237,30506011840787714159041205748667886,42269690548109729736927379731912176,370205900027974678770231356408006350321,364888988044835015278616128166884972018,36997244631459968714779837960820211,30506011848043777960050192268563956,26286993318060046824709805784012277,233962301564917945434092967102612149750,233962301564954213651403263746882573815,22392612131991309025996220290668024,4516285765835347066117178299897,233962301564954213651421284744607831546,271180037271496099726842235054797362684,68704595529392452040070427199986424741279416666397544248612349,904041075565377933207963028057686032226135089380333054,37078681289885978965094750128641535]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6085518436673952482244900322072728115904799728445729665948515465436998899707013632328468523546591259131880476971297816691134130334310816548494729682254762039863380409828917064981187016634823587878398181056492417954798630449653738610703819327732743833316599015155128022626701612633696684502512701674335908020790333537521558931960873390312515017303127653420300996610882047196197403770159595196870660388623517375922924162245634945886725025708167164479996527419512362124672930746879481921198162878985346077023967117132932752042619772000249197090350109498702832856597405251991074972092298027605713973470528927143952622364370348463279325675061337869275219653866636863621268726162680111598920013477434283566459476444948086613414756045818137574059369805209153230852359178010479682167822010690642775810587671129814795595775578546190067079355065123834513965316001120354510569424683395411927462283241366389757195404073285479938136803738425671410206351035655049185419582605155805235420938738714929554896868201203855321213594517648545836056601828479821203720538305772233822645010452848005392631882224936503382636645399851426837086880073363119959175051087421412895404627462222624695154956077219216497978619999076218206782090822070686163395121882265402826117002221043354794891865203380749971234268727667679278400066852834195779154088361194440191326863067205032371419135183387195063553268990292165696108035401056404127688377576304723666171389110461686879304210837389040870241730100711083728518394557903017289389825116933139594047855865168451009079146616602451316127346789029305038298734330450552197939533248240804020238869415921101403198974988769552009635039249948559269251308607311357613811514126013223516540667955170370181030671499032249332847855425207195455550623643797649481491113539053925654367307219991524308172544387168017928239620076250775805318148240688794648122399216213036159852096266243228924801155036026688108310354660351034310464533537771246640089623155953474309105251155922996292182255098786805394485511779543256883226347711846636092118236090490972287867732132488062016876245621058676598582115306915952979875279793048590340855545212826578588253474373515733890077367737397714367715613762960812923458517874274289477593338121164363524217995381104514099071506882891851559241335882567144102067964766777244236257660969603540636800155672068494942176512591104390844767812741026187159059800851035639826433149544973272369474136142287524852612905686323854185683121857190162964257923359514263123618067759753207751601830456955346557295433271380983860419393784011426681411488428974687486745674038616153690795136211168545120780521239997289880339830943871831147093449044100425066095011674129284939299707533735421213891498755344394718044994006494793314247796417687731388937693024901942893443548697202109983946633135079934384074981786010543091277874411871803989776501760914321777475857527972518553855654796790303882315050868878781446601639118241782408075911142779596620682574207492017490186438341298274137469774562283552979352065491157645258562973825137686005902978514080341542306902687219931387893680469810167962195593358304165912094490220172593383241244262093498032554623953718567054515465749593806023462377821756225406528124269228795936144637042002777428672000056777055991400309996772969050527110608198035972907951451682985594450908660532259463852427966886837542641005849687067237030934611793489293994795892220004340282916458652463424639534765954054067033051624248011236292956094165414513485297754481034156446049144753564340656308775375991547523158609120876263713286580957338247850611365966430155534531430667521035502023688006804905569406435773863193189458409396229321399989455548767175621036651622745819742278965538333711081482429672183063616076699253458637124816245560471168299957290290750277011290201715411923541282512958566274449966965865169158689786279707454596219734012115800931074591855687289351895388552469153392762519294201430371933143676937961573626564102844454905929745984447962943553315461586146649627504355942139185944742781508178036572457219305250507666)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [850787727663722854937536428098011226918276921986850677017778656770,33184131812888197010920208041973253,103856217867581424522463737713902342651320371877544287969547784,13045727517036986792203046685924415822942896730077643478537,141577710989310064100982176452918482444,135891429457656179690421641255710763227156842599509316178938661373134212013087353739757609323549791757,63579335717406743266675053165328803386976068802062,66502338992068549752119530147614822992599975040528,196734181541972067974628985725641659922,24015393153007870083274670648595988,28559851265248772635991076624143894,33103031856012343342865699922679320,14318020388172696730525442357800960131483145757,3288099321908715335158465959455,21905626349338176376777806958401056,233962301564954213651349218351524091425,340174603066268696484018608537832042826643364902836038234738454205270805550656,233962301564954213651403263748223276626,15239469276210846076394239111531587454941216623812528298313084874248521472448900732515,30506011840789780032247877854729828,546329209269126762632302446688593689638892361587204096438724302440,750430433181945815379398576720712732711729806218020373497479960170,5538208122125851210063184779738263883616875477388327036373789012881789615543538861839115865983573844571791247326062941807,212686783750385253642010752775200609906,3169243775968500065764688533110,121319087369427323371008308165183199401885728609913,220665883638958728981813157163832841850,3307908780684068553995091121787,3169243775968500050368572724862,28559851256786291736534893338334849,271179793743935201531046476143653557890,3723877189607836898926196856451,24015403004543045903271312713062020,356243407552692432836389369606797596294,24015571418791378817272311907096199,227315350220309965244915521538904233608,3044700021253903744465227673623965535185105791244538081553208020491848168718251946346587873701267455533233203214555173757549340104333,30506001937267399984085400833791632,312789652215115719606213259627930163957272559811051392896436405143253325070339581993327776719133236372716566022821521,233962301564917945434092967101806712466,25962752060549764190503218990454420,30506001937267399875972618813478550,7405826668990339655455143555888901741899178205972399232664,4549891071639085450359005602841166739734107801,68704889768535201986064597818635665702545920870373377569822362,27098319412768532356438579984406172,225985959965216787201858560815813760669,26936753373896624423361113792878239,2341300876746955265890076960502016124556968,30506001937267399713873821238073001,25151990491888110851714699422799532,196734181541973276900448600354816366258,25963197756447100751516811624715958,329668097554835392978500526743519401655,4912455596463658589289255048889,3308064747610334083452219365050,271180037271534788895349201488803272380,116933601937926906882782451130246118097861403416257,112543654968936352920353586962009383450412436821699,25963197755239946611986586878252743,36186334530543126292360011998664392,32453915510861569230414072198469322,21905457970150020451226354687514318,28559851265248772509883690526349018,568964071289049055106095361744197382028601347848952605015576856618281262425892835392823091636014913001376,26611551472500956498200073198606242,153389435255920275085401665405252578050114937409820564248111663770732638732792996415868545576632162213,38182532481023097728443462683584836823498637998476799864023768595863594136467489812869985683338532686480655095742,50624041376037845086194155205267635741782142955936312740386769,568964071289049055106095154233917960391980755488787689602281492197224680535598273806133400954944742332372,568964071289049055106095154228489985245235636994318960795209637982925906856558187221153632065256928942038,233962301564954213651403263746077136866,20991069220409849006627390265351324921694666831773954781526263016677118777193674624944823039460866073079917000330669975508984,1303850240303605927604437002400107173944300207990543459813565870772502670949280452480516331519]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2320898095001003284614624578453795537110179122940799941076517303627048844248034415306599942166584498481982532526086552163114420543111596095346545111748070936476437103607090248904795268430292803348357357019187139656028633478940734933891006687883131730386243582551096303868446158231654094603792237699088903287381525752102269663539096807907661940926169861617872525838668764367170155783000500955347739700603655182204365197361377729304846812546548287343066444902706341730315785837455389898707656944721179440529524049487119987773633020359638249089368655789822904950173159310868698474956372993606020356417348509355208758084494285256519720276849136758094177923999000058207628836776127726205085058631474961427222726261255343858618679634263705515011167628942677067623245519740013343346088488281498690404108499004663712288124924032235074540623957031885571779767126667226757607101113747236288553138013306117848086492142451066760790848672643566094347735353788932593683428155081236154728813182161860960635690027819913376112521545205106735890803059621139372825473970804859448529657188190771996137790070027953421318907156526918804499353998535039137196149756321560440404555417794778912959621604479202346358044420834061875403255005625679865765494093745392777974655046047351206631418397210235743864398535297313069205223956859840308414933487172169628533801665534571626483058490406841009220806685654055209893408430354678889435320289240396898271583045250390134295443742131332326218498542500190407216520130176204994457584576962758848319214444160897013163977681804303946805641428398568218608437713918381871519718787685847620812419868483945435221350652763262092768323734596390741873151828300750787653785996118196936161570080611095877821705859304951595141371190428608292413857685854354568657047834636554670710025665576706807746385394929877309841722273896666275458951434111268809251972830761301560477589817019207719660276836440368518662538004284140243254712895402776912879433692698957365534021042759259618605122010596921736358247072580868981218840703372108153942711744956992758289427001464599828547508132866765513384603001339917054291880449260288658734721860992767684276596620735222046417354781617376543221935400607917404863528490912795609034432388902776420181914038607484210928578256158237535118535046577261113956185023287778172211277111642326902778649347746052757460108760385192312737425037520372004981359859840964660906459612702309016436973555124665166793320120445472046463466403014551017935285592544894312230901106223495611273166951564495723269772984914378582012013106282944456093803689773477296967365781042434668053326429194887755289736161002951221702066544745244027096000085788103684381685133412852274367954856000286325468582635377535168804169691023856078539037804804836738341711200953189866507910858838306275725617834970491544118170717022871949546839312709934854459938736419242167468430276703382005348490272098909978182806341288022217824003581067365512098407723689588722335266074642930202053175661463804740033209106529058908342934685256183310369351389829935062038499457244661375629139858)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [69453621983526495984630756131407468902006303344033076268946489011587635114325950588429651885487659060,33103021987555305858152680600639541,30994037522091017821628415673833526,353584464723875827563219691251489118263,220665883688493256400344882080453662776,26936109651121710567420040023545915,265862394982954168886102676221156923452,200727545634010967032489831789606672446,227315350220309965244987583531793979455,58862568374311256329405420677104155423026272332320249501718621103188973633,42918777177864300894268947977869378,3724005336630465990134320568387,26936258217225494326579274665302085,13384328706086430093132539027127478462285580887142469952943600225789343154008553778922000071366727,285804384990262908855224656473099802697,1328608593064991692509823165238138918017104,7908552188996684620527472134686604652574618750532676338922979305077225855710102343363294215948281852618446931,26611551472499923282298785941788757,993848155982842753663655574120842122105737084078757993,233962301564954213651421278145123620972,3268310416200443119517873313902,2177973983284185192088931761632634967267441,2177973983284185192088931905767614252423282,5516518345920857878089835911286,80356661767205336419247791762621884832238187176470805066389624,160783378864865326135390831065018459898945068505212,401546504414265233750728806486720291108759901489477426010223286402,204715715884220399208252957143729346704,10348721929557946407712505632402277769360349338,25962682735907564281258820534016261,999812544253927809734632836563739448069161348711422395,42269740065711301152138375696882119,354249565232154152938852171278430050760,225985959965216787201858560815813269961,46360584889640346011267724062845235685801551656868835693395198447817971403188412278987134401563214255495122021689480490097101,84326733820939132867348567357255304624603438675881720357781304743302195738499847826000979760908043867795960732110,312791155594304672538564698790715499075195029100295473928867541533476078823161495130776501763143308203338513013381583,312791155594304672538564698790715499075195029100295473927863156156089410221061553406897225911556534409364275399334352,312791155594304672538564698790715499075195029100295473928867541533476078823161495130776501765562488062197470802844113,38182514110632894596992761082851013070702518200719662344832463566098154153217955705152582984700848884914594093522,312791155594304672538564698790715499075195029100295473928867541533476078823117936993644079698226817321966902662240723,312791155594304672538564698790715499075195029100295473927863156156092333625793186923417271896200566623304662512671188,312791155594304672538564698790715499075195029100295473928867541533476078823156053936219184745388906112001443876674005,394058244478055425017387393762518989063868095333323569456384221735729315433855969431206411889835453036129207837628886,3228125138764230041742437529702555558411207436970586680986699544753354656007201044639837519067965439947249671473083816407,394058244478055425017387393762518989063868095333323569456384221750695823842994666777779112142356936179725878448724440,38182514110632894596992761082851013070702518200719662344832463566098154153217291253453585065340571015346200353241,394058244478055425017387393762518989063868095222855186341827643900386428204916660281835647477923994339345621303007706,4660951429520617016234467905621461556482240991298786907328181587658466083156245344623888221711993096588335579,38182514110632894596992761082851013070702518200719662344832463566098154153217291253453585065340571015346200353244,312791155594304672538564698790715499075195029100295473928867541533476078823156050612905766747727894209619604721998301,38182514110632894596992761082851013070702518200719662344832463566098154153217955705152582986029068514614034143710,38182514110632894596992761082851013070702518200719662344807943637444299931483557782148818533009352885180267862495,48102813046637625124192797090151243782210460842633689738992632312058890161732990108003096366018541259785974684129,24957425206978513154312239074256695398743288463324859692874488488816754386410438691021317780420712313479373452217011920804322,3046560694211244281532255746369225512541905329995710411727842833377239171996014404269742481560285916076643437452590160355,204451227295567979760125862496310848706505019091557250604027809708614776945025902944937141981928203698167313891076014626299812324,312791155594304672538564698790715499075195029100295473928867541533476079001616462032399515816743041766649599520512485,26444801136756572501954048243323335134504611323663046090643042669213287947647486445520741841286913183460325907768267312830950,2085264245789765084244903474038808249745622542458577512201775192427733190799686069094731394982056169754730429960240108620349935032807,312791155594304672538564698790715499075195029100295473928666674277943705038718749869233856437828032829115663908968936,38182514110632894596992761082851013070702518200719662344758903780136591488016755291277901095741785507101092714985,312791155594304672538564698790715499075195029100295473928867541533476079001616462697013513709200978218553129660684778,312791155594304672538564698790715499075195029100295473928867541533476078823161494466162503870685371751434982873209323,30506011840789484884316310222445039,4660951429520617016234467905621461556482240991298786907313215079249327385809672644371368361935931304770116081,82372746414473399585556097958683397135452402890454070892910402677992442855332989779019537256722910356894558296562,4398207114772360496430277239626479777913756396282192523767374580849301600202484795366111288848164467020598238544138443251,163012483138807663177438705875712237712258010698595779344171080390763817679616527765290597685645741261964900934045593629603045957339761973750,199035856799238263237511770048240265257470329623476014524278935632587210180969122457890766131624836284116149938988285904805796344,999812545012223927210835572253728060613262038123256313,312791155594304672538564698790715499119662810201510867016330281473321810478243350023319309356561670933726235889605114,69453588567986350900775357837255774705574362172385144748325044185469942049147536632666273519534971387,1043790503143051566570876319565476321339378350438986149832956379424040790014173212375644466275502266620412,8141586158628819130934744450660123121291832237798641998333,220665883797433188340466011341791074814,21905774882800077508576728863316479]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 16124922556645848350685226928443469323749806226205477633535544350679126062505012483241710420928013166215618178082380708109532712974386354253595247454288348035150622117515819044219669324064370120365408806509713411615849370684225715682359774186217323767638965853399068853715467354974105881689691220497013236848216699189190413341968449650734854627408554062153063010344462781240250611022437886639685861774854669211600949661889524783322886001439356406286007691264979810238673112935833391053100572191672770464533853088853067215635866471189416078079858907603891456623370706314453231345647599138279582899122127981179961049987924604372932706952526276740272364321160907954311171496600496166735250635070904580318090311169752195348453175478306782051431669624962075243700779283877296135858515681084283418608827960125815347348788490250598417232297824824108387143121996836207339279241762592019145360213632381878238138849760629151557448705648539109569069650237782169348984091844424183279676017511283148730523756550363370653379068886567592805034752846117018828739408534325821684925086161860132069885521853360099121938087599541257418356558557704288392604970543531116469165267005406930666194725933587757119607525992857805161683935479042454134128297671151679870037723092577311672515420215808901819297640941370575020993557961014926523232296081425649025872030713377954241751451910692144956627563396281636593874976362807748050871631744855489589221089563859977077390110749657688037953308363636430754852687628573543378610188605520827870823739445887017623509853301731698020605677284296419719925595869999141044112659213127186322306489009240944798786066301228312126974424377075652454172479146040967074087548599990096304355102442345497500350180472290570397253359291684201990065898179866750401466856307381012163071957349575690451142612592820580659223696440872192609216140877322848119373493826592077665758262519960462875391118388731195118626449899910649078833687243827207232973966452278227113447002058247710007696795231339872075039901820174339306483403591268822029481409123975460059562038281486360572287269306995741027557501521849871265830929522818407112216263522698738508566217528796278414036423045676703536033901942595572629079255767471578331486562608943917874644900399657734000053171686125661303484195149528256019130211963054018580337617863658056284120607603055463432110785483066776820673193363517664692410207202411543373447046247418241260448263268994170749728188442042342127951108624739534529221480101987645138447357761645583450508423418095124386996754294305910921302181456766679309562548087784525102929945901217057034112949430668685989993285496902450584771571702370372598619781761588916698724147930938028746240999612531743637180733318596849828159869901657042762064616818408635160887045364490572514508737350523833833285349252878684760083791919421520365465213859392904703034579867237291584624701746458476963213885181399107650890656884960458102949866729652406021888284636656421679466508316347087135377013084519231214747653648216674674332294462523409006165439191274772571176221359539596749000269896297061219301898706109614160402332682672023243849394572165)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [212690516020800142246590349681066220033,38182514110632894596992761082851013070702518200719662344807943637444299931484222315017072576339123092921402890756,48102813046637625124192797090151243782210460842633689738992632312058890161732990757060015561269928761660922763782,30505942512518736718875538816244232,289792230989302851790688416096840194570,66695873811487286320617426540375675696233709014824008359713291,7692762861369493924165195981617642892418735844679530638511989402439681693110332969122083548244158129989418512107584068661666696584452576598024100371,980516218044207988565208046100,7185003521376989461186718621927837405915550665658286826965435458624021,38182514110632894596992761082851013070702518200719662344832463566098154153217955705152569686074003168838469917207,225985959965216787201858580607022570011,30506011840787714159045607016864285,2052652364263082182445058595743188119558687,1580507336640417730068196340067532969695440637473921570,4660929027424586455060640279271504552512598020945147187103532792183303607548415836898513347357081725476903459,1633829187754691173478093142959896469710155341717673612888395745031893121299922504246284622372,1782773906576925186282236254757,1069691426925276478632840239654,1747805223165612392653747998189517231200807,33184131783868959159153752777824808,4575717769086439512511479323177,25962742157029449907472015451134506,3723877189607818858133502335531,3723877189607710745351482022444,289791419692917496797961727574533380653,4660951429520617016234467905621461556482240991298786907313215079249327385809185866540879098478221691946375726,28559851264043388645290591843031599,3228125138764230041742437529702555558411207436970586680986699544581700188921812310244230938369178688317894207746024249905,24957425206978513154312239074256695398743288463324859692874488489821139763797107293077701367167566100149656364819639183710770,38182330592665493115992829544425068842440498023809984484281149545673426615757259386483293535705079197510764960309,14274121330313343125339654678985121838117853750,204621648525601571581005268208812286973050129783352,1592405421648405368327849680818911809573156627112073785,66690577303360200516638482261790904947753847081882024176359995,254548858128633433135364193608252960174026189264955661812244526120598766827327389497105300819464261541941089440005483385577380412,5516497791230301218431796681278,1023632800430007266543233395581227646668198404630995310346593756018033444894796978880972011049053958806079,74707103401899699750720371236372188378657625318452111839190604707100543848330946959926409648821953011524325972544,8117961297425506150282801121962150571137931841,7761149374248367142910912776146210475001092674,121319087723320984968784310167092935301088325769795,154207973622649109478481197839203605060,45367528231062207361363309750269246040382162134244083399434056399616600730345948494230947828340923916415753924206921139722821,103855923787075543815617239758058001155006723928314101265144390,2177967337063046902815768285364113329625671,1921983935365441814892974800071802889542218,312791155594304672538564698790715499075195029100295473928867541533476079180022424285826406310388971171610545281407563,204715715824816203021845010916611594830,2814864261346811340001456716493312160275023,343611360027686931152521571837562427984,343613307267783663117537822608703560283,26045684242429415809156585540491868,367548417512821940950581486579595352669,26043574681372147396584235627780709,2221576649798072854049305893588714235107942,10073764948943887904887142037952554674308068687877332791536526606272207414376578582923526856619179573218744938,61480111598117379090061702602490456188256679917721782086986340613621978621556464919200761928066514607881832209005,10714344881840125102140801616388710444607309480504077011464061737432940210292449986676165368191683,26527433120541475198563231674368746843203103557484979420389171155931380748758473067269902614933448262261968791763357110737620,960885816641318008565492386878788065443175457629707053,117291171454832206038518637012326369563018808335154,307077712027238071045613559944280251192,362044114443484910657410681838248147916665290697267008770890688376114989945995824910252004775080966791596458253589313,159656180111490773985229764553085277142847078297356858774191492857998891313837073884093318,395289557171692752492771276751404666871198406035587001945333691358366930561974724423957388054892528900894873824107501,6128947333814364892452062181679786916994619194111348146945245715093057579588999534925773709939621222959651839]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 122618391585069700793040631851802045817036971823594712935177026745750173407075609135058948602896728216778126350119935225647572476751578809065974237198573140562401190576796439563792834540701482796110043585119158512349588566906726830169339930549650358247825525410364006008243062554827940352525929035333504871919038373082918254833206234515401574857894617161038800663261328212499680939960057649698653330395134269914918333780310073306084794829492276788264268812434244374050311245063773954330739449850180819928704579258139717854412298778704955720219244828816812046380157821839373898828472087450336744462547156846132404895805049928051610760273255201327155170764375275650392529510191416134563984908497297437429913152682230606959082605359303820999892174689508603505695492471142792418248197573764267892338334680943559452111190157096993776524204241806284635747775008337845333139642857190185953684747950860931364575177864244584786623802870374928084099626555666014249565267199495453780056717948571722279809639248043673696962665679138898023829979022725998329212623047649038898949563680046802884237266363148120415172139725929807714911947163082232287224462354610927793127559370986025542041084864190660349468285364239107293258722683360662229725284882040960985129740245072235837817347401571995150646420477485603185340602034361926476339382079848204100567034530912485512383141292072820129627567475363205102071473562341031753466482189217852760598489106692119866159036378355695422673543467280865690229746330145663337006471063204622210809671765898200930014721198311966694100643474656638068024734720011058915733511578768232369973102701708851193234250906172429111580895469432131613998935516000027072334320996079546048974738538499236744947510666534809408195897860554593492561982269248171922675497319894526359884874974981376110559208992895338111894086233558752956122464899007496430293712515740917328110696901017729019464725037681011323104069681331217011038147096721173902962373671669238270729155138866696421408232329088987609217976954632731153408668142362327859301077784716509325385805113494789957975740366957930413864358941613269464862577666988928809200048011193501483980158201918245259789727503135263157213737780235113487421732491726717707960122867185355568931290374824786960732552517275977032181452753797263027869086584495170123778163232287816619099039213242043909075691658084310419951395019975171793306181268645600479018036065512067527678891172590986391080383421373459138088700439521900605808165670527113866533007424211208181443541233114511170337028071179425032682983294539473228846410165060556074434909670603528994737931263899060434692196634899151390616695632954788589013085854190247254022074451969892750597789877141818501971835014071807915509305161113980993863959436376788551045570570820927613452285465099973211053455259434864085788570795409541004989348945998389759312980191769921909730065078187058638357741788455282751627514233898685638876476264704900328591605459078373703961726768017125399215741264660346886716453635383597140475923226)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [351589486519064218131366043956168498211,7358112521159067478108251307990923221939208989284825104613673116959179049170166204573233167841807214424726750,5890273409660052545260954318174944690733817319063812891910023027306552690960084324985428358402020010218331456,233962301564954217193286210090343341404,1916683649767207418203729103583226855693661,5890273409660052545260954318226835830195647718125388121702566846370393186925032741564568887381002932289904113,14583610592312392539004367314324390423684035530914559256285424349429878745136282425975656828354019308486927476081012672423113762225102328,61480111575717471011246816515254642240477781203000454327367141955431142618885472206338856889918935676048468188667,31568660780890181505261237942420939613050781210636005130856945635375356710354666761598956265290046267851199425268382487911935]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 6517648683834923764846076810597064122937536117958910458048677684712150576760308827349615453652349321303749513428689075684201639411607405300707093050431420907762968002760799872555684198764700907387732702703582147292789323114620218773752978618048032508071403805732239202649992505934390139638732175097195243605845049180416110636276884191785714829493925112111744058554482517077022115406324289307887094898310371059468558013458120355083176865405077107212936145154694540846481386158479836607710153725845758702029809020176003469089064684419149071190907212511238877419498629850801360945695540969200830611073562249233454795464651562409412865833877708048262380743296267641025056116414692738647130836030278319459601112910627398470874152568608697133647996279362547553828763122460045697847912721905342777684478664662591505609141120068074186792664369329324186741364601630669506673501061874824014207527409338825889784394640165519725707614366256454072371755074461702258420596987505258812704535739323469490986485172605987942004713616553123077729423406471004521904807144492134624184176592920620288470011196302116620043539716813035485083379431976575946325247357011343327144156625451889117827768670549918839827716513417887857198882893726948177119602025964019229474117354782389420374315067369792120404023256669764790735291488829064381746169867728726504939284117146423788241787760590024184506571406955934578577732963142140839284057983590229937402848169601009643135446943695129163045481728904356765882804945263250509008746911331980730127865488937222233741671357032257191782306319051146134681118350791591368537128333417439835680483793841627761461996025508100664451243656548560687147976277443689124572436663828066132537396327556194973259139214629814151942086355857873283760485048797503097966841618300652034114975814205674349626348890151052251469453187218994244861621259268172911495595084763511892314120976778172837224076639962249146777674316858343007092201726919637055763386940787529582292162452264779065155165777525633460447987862188571084923080492172358579112471228815694007922169979661747119224330721714500685016853359307880891578038109910276636456138859112250831605889965510933473753394144992466289145845253674319862025392962626013407220026982197240231003326058943618005125226680169802190291878428279905192842840333491475378405481652063857352799313255488737526491952891673644123596543625232677788658562253937237745945400313715157307562504121061651511007310894052748218901727304536348301724552999493684991180713655846682766390620602470744679253377918156276419307097384298439476821515449711690790142734324956562470301022858927167344859692713853600619794362757906207108093246950406268931488737738657565345868963950887224162940137933670023398563221827243749009573280253781343401824292440624)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [26044832473190581512710137834380832,69453588567986350900775357837255774705574362172385144748325044185469942049147536632666273519534972522,20990958231111199214770351595848546955510983931723780581943983190657937091841880156512371015213669233705402608367321808477877,26527433120540272653020906832119860699699473739789111953092139389685921861690151230785239655414418143671610119024609744494265,5890273409660052545260954318174944690733817319063812891910023027306552690960084324985427472904248079807520558,5890273409660052545260954318174944690733817319063812891910023027306552690960084324985427472904248081149697953,395289557171692752492771227853092093351746389391897770902846648624182714651241171366989853958042018777614489296674803,26527433132855353741972869911542433110345722601704643854045614892007373092901642212434955139106975981023058445703359831842815]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 476494638416276323338208838467701745856183773892618404845558891969811491278270550961027896043375632233427388920141082966087417294300970249246576429299309702861895190639830035834128031652249558990652843759671793768070036162346986760464403220914305585438736580113996531056870757652170104573575121786778328393270095261657528392754135954190267601732886302316541779264091400066473736805408183932452383570110981375773046098724831723782109908789441282494598672712997104300631245268132006198142567025280051187281464773570746789764186228427698796833442565553466127060694360517294477644369926971852441435673601121301140252816987422647652160559428342589543540346926601970791869578010193644367302381928305169879407120321885012477221305999503888776887119737003457214505789926563773736472289695771322327948725682820443415805290904437272110150321073478048498018325790563032402571875146703170648775152634285866928160570641491630513637467261744566066216967759452030522208540552690216959327394725843525946604298413067455902510474465755980481277444253625003328285241186682846056651584081335452181495898412127974293047375020662084866350805478441479425154256160208939195171815412728120657400708307761791065049771400477721933265300560114103800899780811455516633686313432008630794176281061024189770258484279363998480426669182553140006607643468602083109598184632962520753926030743345721311414003239045929577684787244369144274178358987913489820718758178845329777114887298268222286210006085992378123546560362331610294914109732099075987971165197269218723148254572388806441602412927973323884676502713834723735871208894314986664332850502402273404705701925219921311057855544561950528872183407493730796345913051903432235515004996062674931015240086757437371894714188075090263693870718247707313851645561361843345112217172811469190139710001107331841555665919436912769617809885036264663613900527000331213530417320426635257850610382930019989432776804627738112381320517726365328987032016609437843426542684949354099009852556315729978102796291308871276095937067558463672334997155147222080696950395360238025252815021587655041227003028658999597888315076587600855828834574096658068100941382087870394821919620528862544302464197705626925544361394684905476878441710302654638840706345540996484003397160081666062334379956204772155110029534309320906059875976714208735252892060073913396907775860304974155758185957470668625207162058877985941464373668661306369286049949937891356635873199365482877983046403850358786029004550270595751632824977798981369285239455805500953309176809287984843383967528498904642567169319287800803643760744501052698521507282215843826179509652417476596260798270170118381882918437847161426978799190323911755784642961885494605687585925134586919286560660262110127719297198850579692781984286813)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [26527433132855353741972870732295451662955421761991734449696014928096585808446200038433595764770909484925284891059725178871809,5890273409660052545260954318174944690733817319063812891910023027306552690960084344797305870838183642714448175,312789652215109005567408174251958515993758085783359350560583652857907824450983886368226311220996332664822923467530582,646600121293898974796609998278426778430722731468661126,3238212052651303990262359134749541052074670294881576307909698397350791012513884928989630720119757475254560054252293693942,312764173596173984534540532291920391413101315648548434418003571370670112888938191208506543264264146316176593653321362994670707198,1780225902381883854858930786178910772974764542843314975073036582303500557156022394261976568499489578972187801315499534848943137595903]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 75021735202397395571812805216943075502287682891209549263828458703265647862292923504805441722788964718360483551304677286753616518625767930737452338106048841143344544021401362162334713484608326355034461118960644667958605583164801845268836765775817883322146260710233946255121207047042798348178950430605788787933000833915093725815026210943826946740999532055571792650372632718285831320179623817285142124884794858095516934539494413774256233888978650902113048374143390872430017171561555030673937525645974028156093671451188047469368694058054362081545384337986693985408502573058047941440245235684268215799707833792340618454775565323814341273245462183394500793916639250404794362149995098627108473645198279232145212913978276676229097059997731974504455369288839143501708772957359253308128688748118207673539318472720511370402670782570909980215976585326766255734192239518157434951714064905432267584270044437270367597811441592783877331164449172419016048713149404366911202104144237331486095455856040562277747566224845675130849802690974108066644230946986316968592471779991940406166146733582064155297993732852597305962350206935315027873770634792426259695511930110591004861263166929695262242269751760090217926824806313937389241181027849206182151699768275640297680251151263038731963680945184250431528103228469592508041975461216965356073009296477822920248977419812949487766351462823370010376361793343077591471401975752657029018687025787868974083306802809373184357541580690017131878068079643100313353904334893318259557951101437098928950885925327286565311904564924889096565688057097678531806643206737162969555116857852889193116813164424924636397915961342364387088201392207473806366478507937856972637179960178224043349630347080856495741473903069919574026441618717839793729115637057866214570423044528301320103447694365914065349586786547907333450362099036991900848039229583613964689241275076861369199968561878754037141921778573354263955063557638474496794951819665874821705943418008645683623273358935581535637739741660170157389528239927608790507036926789322650849023920820240472235669202191377240550798170848779595809712921740734824747404399545445525667009805619916464221385386578950167593098605748273979426802421479216412869001583183318467871464008323168285074198344200119058530538614257192353744760192668908120287406477509078207038295599873951523763017867899837605028294451370580978455282820412614515237556030699948091841844914418890947923303164316419537430454766309604371447922296636542183290557586825749067370303510858384985182747721070194197820565230188117570275539408207042119216899934883078072687992181085319926576283522128981913932862278801839723011412668649585743142668113810349185393592597535345155898528934491508951711906421218856670529269986328315502818560)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [5659071311553604619876379963934037021263430532386694909067836061214684410613182028301069876141242240839764413965974741611,5124467356060794499067518193654622116331298031359660132165424957169921082332201160614703768827587048999511904703177925228,87771913553179093379690537127945865635342678662280054069411378685321235926987154590443762960620954244,30506011848043778158188784126796421,61480111598117379090057628530537787216084143026344962727964382385266352029821702353793402523994135478676758831753,303082807254484881892779219302358295178,1547554128651186853128318653436567319229997527168656011,312791155594304672538564698790715499075195029100295473928867541533476079180022418303489089273995590057278941322912398,4660951429520617016234467905621461556482240991298786907313215079249283825679266185620418025886246908727501494,199035856799238263237511770048240265257470329623476014524278935632587210180969122457667747785286795430271757943747198500391199430,89959164277962105304063039355063487000695848093173266505837149291731188926186530513667276137644008412,23853213104340875800282304516039645,2221506864030021835537510339919148156199902,38182514110632894596992761082851013070702518200719662344709857929210133105409066544467118298818733910334992655328,402582038136814802204468195,10544766659305177203909880124859981902607642170569716671460,568963797548903444365530597652675292855467650135680165404742024819875596084281109632876281599657561400293,4660951430614709638037664431246944132617228326285144264120851218177545602729448060084849795329474258958132198,38182514110632894596992761082851013070702518200719662344832463566098288023034661560765527042334708777186299585514,4660951429520617016234467905621461556482240991298786907313215079338552149993326073151883307821529940740908012,4660951429520617016234467905621461556482240991298786907313215079338552146005479628445063306215793963919582205,10544766659304864993477100695928022848288528287937260430335]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 89176294400306134619272118339492852440264391706146776016015537637306985310168990818502277046078001630374322969358617311989503407193950392086254901457572479887266438219317994269962427829350409133000919185860870579177976373953469396379103820399010175064207406816147545303444927902369155695307930484295687961784784111461838769819721386786231077361199454079214902582812129776456412567064166896145131565457248710256971327641332784191238793752055805642939644281133710465235702803026223772531750017592795907478995281126285673055550021364139202790307286876651391779445563078445647619871815247655981339303581103605563282720270256058953284331572228736375644317150087766257753549472149880929494482464281889892948838303840534885303421750695515679565086498643217652883149131070103496965830306653156610305394757324605898337151747021749807251854789695899991181506788851031270682838629181804500601618398783990907026979647152303690342219074497586863384550887731232713770644732637700304696612950974292935804011110941541209601507205463465488930937939903899165460065877622834000947250261464294564361426814000326855582665437056709914203319478960994429216457381470903578455108637139143239242513546825065447740801127308418440061535686072763642341380584066866611978148905146814918554413775062249730101803135358606568531206266242917185257840540514456848065704457190880750357599365795081317899532868374377376769704008116643457178046246218107631890363540159264618439933783114973993571708951891055251883156330890163575983151529047133534254385176706761694088241622858729816837686940378985923506778296425386758747022749440814259314132404354858729599142618606324131016864225871796980571855508562997902303815027752520825887894811155576292536918195937125999981810749008883976779013016995716839717356336563104739652584541747905888684184453953897363830756809698650898193239897092020473246404420602186460467440644438154609337993444778632415956544857677911746930245887142090657176578737144141592329416323812144688528534201414230294019194453147626010367437477514218332520696316442613836560610489574705342511732601020860703761171676547767684547541010791157158350551856606371436248204469452018020400829620038797854755723006418001615815942693783267932969205749501625487094693930690764700523638467432349686557567034198602312206814876651928737735468645250606702274517289277806244763770998833800977272515818199586024431773187870585490781733481420961637229038221782431349555485893739088708506379682015743270810912680817676744945562753208288474012553679588100229943579957457276421987488973119750586354474637597588310055261864841031431712163888515709982407662910008857680115375365095761197549220397947382598440093573625616028167133217703714933877868308593622424151948063322244825541711296522115506896307837115602145963247473546633020636043900081622770354208708571409852421009665058891956384128412335679505120776853)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4660951429520617016234467905621461556482240991298786907313215079249283823684694005385435096385157995088159779,265862475864986437616181156932298908823,265859879558094800544794316312158938265,674797538627366089404875583003498027986796359823337514449776990898236982381816330679232522565192021781990021473084571,20990958234806339896299984535191399897218986714966006570790308138064758995708305772176697726786392511604281357992434769962142,377089878832619486301735822971659062756059217676927816167977768669889402934653066256485472703177771242565065519190401513093702816,20991059121181482437643886496492717507118601058845236146657725688672605417848169166641411402837216067644243602222692238992545,265862476172013705378626751389585908899,312791155594304672538564698790715499075195934057289948375348783285024512739769148285086083548966695817955975536682148,38182514110632894596992761082851013070702628669102776901287693272097718840305180336985366826121994180638015595685,575683852328279966741267062991764151439004734764049087763019454671275939720801253122554276788105533039782,4660951429520617016258343306751582721605277142509361684938455582458004088074988471730815999619101875742287015,4660951429520617016258342942204723206822392220301484487533293456913868946306705188004472826316289798746252456,5124467356060794505788119752276425262410301274451404757555604203942099266406573911828284034790775935061325355074002724009,312791155594304672538564698790715499075195934057289948375348783285024512739780039979932611972344097359732646086812842,2562385146628543877435922012493541368423997678389620522417054975500448568727630259296078757278276300334194436169323881643,38182514110632894596992761082851013070702628669102776901287693272097718840299198161967227387840473482554712892588,4660951429520617016234467905621461556482254476208835070957970370129116069373028689924309508655332624322110637,38182514110632894596992761082851013070702628669102776901287693272097718840305180093626166980276242251692365685934,4398207114772397223765380057404489927230333257610990018414015370508799624937116898250394977946061957168536258995615278255,5255594769605904364089467817095545350365390499966699710258202457470420661570776460608452642491782396018541451733889033393,5406898473400059164264619331080096827376896698765287025463123904142724233173325749356283424910540472079238903216667206834,5295942423951012310802841554158092410901792152979656327646181509916368280664789604274540851136784549634727438795963212979,651402597448256867372584874416581966728295142333082634891864935196866298168086994248079569304540867823088383660500148,636626845124608937667980234379028111551390240106658092391384325170274152503775540268799219458959024457785898164135094,641552095899158247569515114391546063277025207515466273224877861845804867725212691595226002740819638912886726662923447,69453588576136484099058941328898178988204462099951420147591978578884265702472634469707670477770695864,38182514110632894596992761082851013070702628669102776901287693272097718840303186495021404850286931628468960601273,38182514110632894596992761082851013070702628669102776901287708238606128022560663636449593507779771659598545659067,2562385146628543877435922012493541368423997678389620522421992092043948882808493298812534341542685025500288336327459579068,568963797548903444364559070510432318906523558508152698646632700103672341677236048412009963273601450878142,656327848222806177274119754429099918453930109741890815725358471872397013746444961767434991526285110122404611123946687,38182514110632894596992761082851013070702628669102776901287693272097718840303851109009393787909100489799907779776,568963797548903444364559070510432318906523558508152698646632700103672341514996583460456609998245613118657,4660951429520617016234467905621461556482254476208835070957970370129116069372460683415367087609008285569623234,4660951429520617016234467905621461556482240991298786907313215079249283825679266195523938340169289107920495811,4660951429520617016234467905621461556482240991298786907313215079249283827673108159485914175231841276975490244,4660951429520617016234467905621461556482240991298786907313215079249283823684694005385435096385157995088159941,568963797548903444364559070510432318906523558508152698650286543508878726689209228586257875594604867331270,568963797548903444364559070510432318906523558508152698646632700103672341514976771582058676062685122110663,38182514110632894596992761082851013070702628669102776901287693272097718840303186495011501329972648586269767607496,568963797548903444364559070510432318906523558508152698646632700103672341514976771582796599882023440590025,4660951429520617016234467905621461556482254476208835070957970370129116069373028590884269334380878808605631690,464243068015383091934612174958476291375196278185889976936161150412857840228074216507880250988361920066996794160161995,5366550819054951217551245594017549766840495045752330408075145454298543210835201256278245543337841928269089609442402608332,360143129065047329785280953599522960916130491778797554906613643218017071065071222682642653252101993907630607158707548430627087566,44045416305796941449048793319695864069935886000173625855362143040132835320561427431287803021943578511141233552551071900083407,171958756320715009588879959051035368571939954535364782650495093634673341156328956764202786693468931194782457371524852845652321488,38182514110632894596992761082851013070702518200719662344709857929210133116300761390995541676220275687005542786257,4660951429520617016234467905621461556482240991298786907313215079249283823685180803027800396485448951291552978,312791155594304672538564698790715499075195934057289948375348905890661400760816957174246769006399023015242780089885907,3792992299595741295729669848578214405920830578247022329943958793075232287170861286908850060436275638904077526146671027413,568963797548903444364559070510432318906523558508152698646632700103672342082983280525217646206362193077462,568963797548903444364559070510432318906523558508152698646632700103672342245222750313802443513541817378007,568963797548903444364559070510432318906523558508152698650286543508878726689308268626432150048420583810264,38182514110632894596992761082851013070702628669102776901287723204382894291006546123292107059464564515914618348761,2562385146628543877435922012493541368423997678389620522425282900242268967909881890871910137440816606971902852665991865562,5366550819054951217551245594017549766840495045752330408075145454298543210835201212714126235927348134439536666346327745755,3046560694211244308410014540264541481913854267118868933853249644585858238807719648331870859698553504872284391356399461596,2562385146628543877435922012493541368423997678389620522421991891127593625635341272846093054597489062553110471380712924381,568963797548903444364559070510432318906523558508152698646632700103672342082884240485043371752546476598494,20991059121181031443955073126347090890129388981367771319640514357089938668803308577375462616616878544058263222643025925743840,19898618763724431227347277063066889688671821335649388379790273529330699208199381536828075778993109866551512307611844002570152200164713697,38182514110632894596992761082851013070702628669102776901287693272097718840301191922831266346895573544766451852514,4660951429520617016234467905621461556482240991298786907313215079249327385809834923460074349865723566894458083,38182514110632894596992761082851013070702628669102776901287693272097718840301192003960904761207107335376104170724,6110449276795099410375591424155270042600955654702809066335583300826866214240589428731787969271127044989756645,16815741970008914239983919107045335599935497448,312791155594304672538564698790715499075195029100295473928867541533476079180022424285258498841486724399740021708530922,24296369238188264555360326226880989739803298699426488937908350163343879724110685843544607326406377971420121950657838256858351,568963797548903444364559070510432318906523558508152698646632700103672341677315281411555671643018781369725,898207095201867469811020329310134957741330939172486039384488411326308916558700422227370735402869772625338,204324179946126141067651570660202003680312333979442633063245609291581422908014452788599873343623724388799233098409572250134605555765753259519]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 11512398444354312044814422191746033971566589446403586019539407169764280883482699627548610205690544168365168422755904433737140342307617460583556502794671316408089981290259711862683859800133200987128166067258552985505049205803392486736341767262530830669297054302504999012189710478864211211073307998892607363622237742079994225541039100106894873493044195817421429005839454199210453280643721508456978705560949216443479345442889669937944852078801532868480367121713512448636351992628752112912442842518234046643729337059785816533692667769550122532213948249549227973527193734870757481273680784999560212028773962262844996593699627093000646104644814892936677138123299026810194413424090665658874437110692724205447179382403066721210209864474929975558703880698539164613650389410354603118336114687880020206650210248692447436128024432574035185047468662912653557405667815368131878495217119659385582912108598740175726705887226840592845778392411868130457609376645681281192840194644674830144897298079816264070662447336835040521741746657307373075038288886870440192468487498464642797798612799553614002526588220843247497563908378016263475632112064066851682440909728882310695296874603392037298527445258261557192148371015819499050186016672509858644353954315727150156520740079356905587328501214238416039036579649311643831887749691462961567914716420113465125643131008322354355396168864420539176339232198281816021568410026449465428781268158039845461669477353455544035974379959483896192215163761716671577353543312531959474250150348505147866643295497236364060499939120146908256164793824174210896707906221876360418021656710118258669417568603853872298170777551036230256638514179655470258740764072045144904461381453859922008195538429260220859048595903020536203117960933353764864075519105315065355503266658134956881223027342324724262477936151494541657471200120845254020934555308916191514374869001634201160361214056005742764708430693756219693692364467883716622734623993503168701080670257465983963314449119447532103875598668680536112817135173830252696277800704318088026439255567067732699378238607388366684687343461411983914527277407684274256808712890005686544586000763059985745700886332431963811119383825169557723738395262487969164022435741021968114795966798401592430514111844921544017727124509074394760138891751617526842429829571990579535648302153609023834670000959804724375489534008077118804692389152866898723545007753544947578932519089292752802816207332567086725545546712206864349399271432821546796701810099124682889845798121665263361604489928812408629732310246052937759360382815129889361991634750244718167799682128758952584035735864431128799851289757746772407512036378576949345772015265832278332297447784910810424164835861364944560962223141624042300417267233278246929050406038378100336370570288654966169257090273344730258966237282673558564919592227953053388549098678251970037222003851049398625221827146220143946028984756139270141401413063483453205000799145148480463914041080512090471604028389023905934348250271753276415010908973763102924880686059303294475094748168847105527661248779762783691128757206043090222148046163722297278580)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [568963797548903444364559070510432318906523558508152698646632700103672341758365686826469071016800779609673,38182514110632894596992761082851013070702518200719662344832463566098154153217956354229308009588893463910662907553,103851068583775007283820419351136456763417862219162007405438632,70908838676465706635210196458142623411712700846614754281760425,109644420801009212623415559399122079288874372971212178433669084749420765918980913822678894730851493555,312791155594304672538564698790715499075195029100295473928867541533480098577199372164917024883023514645639739098638004,38182514110632894596992761082851013070702518200719662344832463566098154196780081008349740283542273738525460506296,4660951429520617016234467905621461556482240991298786907328181587658466088474130982464567905705843962222323391,225983444946425934394726011147863107264,4660951429520617016234467905621461556482240991298786907328181587658466083156245344623888221711993096319903425,568963797548903444364559070510432318906523558508152698646632700103677659400515572220830471640391083992772,289791500505637215537536064767609186029,238297292897628708026463924022922602854958940614821240568067177261519059092563209222078705502567914846386661780716802162368292621,4660951429520617016250880665189065018619969909472520820523422818331424581576991424398311196808133509638104918,160032353497712349936282669013162234757254152252866101542351609206442318842670382969387914334296082023358849238420084172975304152530511046491,312791155594304672539666140440402498621725028338883711481674913335536801415575863031797115596362073423676410209347459,312791155722771952282320536951360617693734527154016666417577478844877932066563620249303687574730422810641477706819582,4660951429520617016250880665189065018619969909472520820523422818331424581576991424398310458884314171319625727]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 22368532389502637039863002979588105318721264746705839608886489230580060710359878923023685462168153457375074880774876195329884479632427909554229066487426000554799597528228090539408708895933811962973921323332681289264647475855713678446642109961715712722574142217163362196570068177090973450250022922540908923106541082811570426098985244024382685134671207868663625755568067993648733653078035228467472342085951809205304503332499549695052344956678562226721482189778088117278179303984000179746123082638681673198881066890257777279244666301161577977700407564154531508934403498108441376284006877495866901979317806891662428872822050035478706492503218055816298988834667807975400837604942668500703462130714548151147178642725169316820949731314818313480889460348743427607084410673177179396130648643308572907791919383019244867298190180912504557809223450319536760170966313388766677299573453357990601838393463122022497945508199800528219321820838967688069824146942139703782420946760451114781204804055780667211993874691504089528277617471934955012187070161268369986337099264607738856021476521849178750044541131362260088926504816653273958354481330378861008336987782843110140334188390176002142229096853404142818925175379575918258903940737672312522692236261493378426902464770113796142649678588853107735266097900443398057246818528445544196345479268552210985360384547511769129621679732616134733165162322831528753487110586029324082955491212162045842611638648890437937970104507362837633764374828387617785397970333025098706563204737753345041171572511932623557966974549865929490444535753265417080851614020969692849215120411971515096718235742454658947812492973940650023100817893849165956161627860682532321690077864180516644092535179929149245292830379943362039561808930622891457794113431508790224380087479813651380665222854263029879165518613406422748260091482479989786443422477891405587875592083437953895085273811820665068471420666656233861046609623893641298548631124171572253521635692937574005324917689170024003520869055137942833068338795638003965290920484490627798774053768667252054139210455284343265656559846987734661565730364985899643846822438491519348178178447807072057482237937285650259112562084417769828314049929406325157753880071261032921817441986295804648286786578173373546040736283684380946409995879083365735855844816578610606059001969295590887447103502485135535397183348981860278829651626918933316575560749835270780969211538551800521345536774904375052892629089807701779679700828070053473240304311812691038852128113869014420081849722318677144829015517944977978595019544479483750942813416525987627522608204783242306854855207971492636899662693832374034736798964878411024727874451082456192952866658193411401517832326900499526891943655018617668498522213995394242282294601438286245105917394451890555063912)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [568963797548903444366562581199837038405758045589907326724050637003347727243285085986121882188026631792684,2562385146628543877445491935366702107500868117954932426139418798158767810107179894751246774141774035107667940199381444653,312791155594304672539732890037761764719952786191892473283082691319597491183143693089525522723807664019109821450135598,2562385146628543877445491935366702107500868117955153335942409430501245311628802933604986556903172332558578103181763520560,2562385146628543877445219363404194747026790605338568759517093439079924668351796734536949005908673255435463173406816577585,2384667895700221507791916564374749737845200169318058388744860644031819521112491002703216438905307620768749940002046835817709282895923,312791155594304672539699523394934911468029970428941257983014401427987712572549004461388150649899227228634572503754804,3044563282900975430826688278082819959876164362436922172476320855455080220602910842901325964759491035107199260151852178359731039086645,38182514110632894597135364046196670942021431296380748795600667093431924082192553566013283181792399707663627298872,312791155594304672539732902266443128357039565179991537345374048016407750699642521312603014247050597724277199339628602,312791155594304672539699515240325500499915363315152444766064325147801772197475317313760020640023961928672835377670203,19535199401576214480871634702992284490689765604096478867823555911390157401448640536407542635350920229025006744620359696990094600179918908,312791155594304672539733028563669096777233953810423960856034965994472799701546567327407842304940591159631015611312189,312791155594304672539732902266443128357039565179991534053561390789086322603951928258791271541877149263902092847851582,312791155594304672538664896519801309678755275007523872579834277261550883408872950567961182196738789096297177664301119,2297891170954205177217217210434,5397422860280883610848076297764842158615013581,641552095899158247569515114391546063277025207515466273224877861845809618140860802122205782030283750018943006143523241,315254232085266469600699777742312414735048856229746472437095490911819799143823373526658537707866615256516698860267947,312791155594329313013574148228783473395238210161692489207524326170625700326150912692954537375585720431830703347444140,38483182627596004523163280927345453098230599560350807791285069443455670966718702304396568988788628059108946323885,315254232085266469600699777742311989776228681851512208804803373267058971117327330871138263873901984871204310220908974,4697654129345215367372964724165815181159405514152359977341086290390040765171805648525564410052212237621373359,433460250674449904229666568315988980676509666768631797148041118971186001351888693590328815355561649526429700673612210,21156353375352769522655719029583587615903467144105996822916579957312937662688998363921798724438102893080151141168029383109046,312791155594304672539732890035275027061809824643816182179597970609186672136451700872416397043517590253799190120475063,24957425206978513374494839115015315064397822053910674494218661900165480992172431360240430633892356797291801067627267949177279,312791155594304672539465899812880758370924978685595313817701820026653639037005018848328521914102873830539496792369626,312791155594304672539465920184236260954685917600964266392665897693466492660961329999435489049691527086938521415559677,67929199272183107031781063255374007237815907414998955392538825534543559750959606718538424228290948300117931852508660813832212500611606853044651218283007]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1788394808393137627769493604540990768719857487939887197597435231348577847587171258375086997425956274786034477979632825789824986257881665087661292978197983623124126988309689961121502457994369049298216573291582241113157361925034400828206527570652701438320254145731545177525441218007858833173986421378888945319702652702567778041925018709191368445282851259886997777484154201567544133769166184376004890991457052696385014952792030513232173311132293216502886884560468605414046364816553421827771244148275252889990858665283142679779959886531654677590962202361736921074145684060882045939550643286721182572819870526928692553752783812118555064658384892664133024729677330511514887391408575226788761934832079222532038692598501839951759395181592939587735716164407724779976514605927062805624833666107374810846978339156530884658520406636980976032174881034012179001385326310526412153125459989430065887450380617673452070323690836938345645041843555293167060441753106208741646907951083151686937959736248303743534085830639426152835790297355998809602281877463056246795915831237211997986921448571917905313998425468762388611565142572397560557820720444814475534296556502959702846818791247651204666838994260074724853698776838481012687046687109258576068066301173135041504752860422801964929919637409950546489405727931283840742666573449900899003684180163408337365404453980717144096908253478342014487497781286904929267651603950402178756132541502990571924975962563974207268570212937760819332929049729872820145526850817317696530052773606340251988185546436930953795618127408578464403395935007862297969899695294181975233989547867919831273883867200615880190843829239663447333369264895871274327194849007071113357977526002152803182418592903416829010286978196337410181596220061574783841909066460790960412083929089861573361724720546732250850965451046756844260722990876136360256232847520005751348628751787852465053428793157479364580874990892918527539166464971756676752275629875895160114642276276446856466566113493248539696765612024140229527668099398355684049658218509446679915283276315822547744095554997927911266528364535883648524519191444377198254707373600730847807957112239777505076334456324200657585488255084466198360440086777615831782272540509015724668483672762500903895086062441599271857405123095464836466362504987382328067828105585194454808191976933358126267484776843331579713380330543717613323170633226190151396592450621509259352137020345621016915802996252526664554596930585875583032454063818531451539674489011352592708027912267537462702938089833688938968280200717055061798631034731178765083595283512934643342179514103088359509842855724272390199576070696922009259722510035233567680995043934069643347854701131100491303857925986254284279209844301719294302936620332794870176576318684280694186471466073225795584070480414134612369190061005840146426290122232046147101761802939049548557304035554354433972676995076460279970062507055269639196798760919000155524580930730065853212032935392989430)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [568963797548903444366198330782544714204960646482377916929055185721024786063404286628325977252075489307221,312791155594304672539733004119734704036865983922057544858944662583272564212367187793369614038888035291325408712174168,568963797548903444364559070510432318987409981130460195374926627616008428577520647139714124167869519473247,4660951429520617016252372634898294378546436056216961283043724186783816624729880921873136239175917440447130209,2562385146628543877436469425949614452397816647368816576371161628915218996429471191439839072421290491708042033995203062371,4697654129345215395891468392641104681520861786172799598417423434762132763433565264153367710861869399371000422,1390277958089111425217004305143548744355824936496594890301327240512540254075846053264260448124509076590645320945083745824497212748086386700167792,17355126857872043536906313882881074888642451598316024270057575036844873884624583037176648569916719337992422281749159441660727391275821695,568963797548903444364984162724903633535635982790613217612403681446617198294585689205906710654709689068319,2562372830946191305915367538839115828953755161516630912231580319275429532778265389472953736779314389420989924505433516834,94535326036269037404041544187475899011805116570118485384495121082816535281070427746573745477853384818859867506155637685328531899346170522405,482184602079651576656630825921912335052504252505580805131483789408811725466409,20991059121182384259640949541280052480539322050279183934372061511547449735342325358730248817883443350726937256604709328890736,774433390889115954413908329983801512190650491628931291614850364139342148910869744065446401061803399448160834511250129025058907890625224921688956,133602099556340123725865844353060416422,8925191253242001990347982154869711,1408686131779388144475985685380631362044311328628970299574953661513756021335234032824563767142835512468440873813425853408929313303551]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1431568619745140110741660780317554376828578166059362162148811287785964657027339339639125319484327522018863226309197286862526084561967152141843803419901413615084545624061729086299550833945273822784864546842411485194498967603931035438537831283055319720451244504725339493406837253888147130479342933119034050368682071351061084111581962776984583651540774949086898705930280625705645719221995317289405784100781903052303863823068031737727047229381250195195118364013372846152681694605463292505955823086787227847325310880499636260448468718514945324533295584103004364837530575872227825419154117111024905064518351884896496189569290370982281223012638602382348267874562628042744902342311264426547303460530873475038818031951109744680279685866529562977363999129278135513712386686768203203753392638721383746267010985565613441986126103995348318635353174844555928059475236027917718640233630753232148354735067619686521004442037731428054006475960791276581916235159661494528410463803174403981596534798276678982166094724356206399379006063158515255255909773749144138102517311700481252530130858263946257633704579820885566192143214671551787028601728926057723346359950048569422037605232223126131120178296431055559524220737113652844554735383902337049687390047406634136407710550024001300173693050753162069311319474343438404850705695957579121665439892710150686554931480742002799818469840485198313072550216673491535947114519548979738003915495672134305760403628314583610847645209717431056197072739808454163178570461349958176984587723331477466321439368189990527752326629523434035305713106882812272293206848683687190000699403388690504671019751079866009304166655062248977577096765042999409394507941945510954928737117549231551062298968946720427918177190320825072250419221575509428671823667175224005174673799729408371132286632017766908135461370140938941437058324665705379536949596228206849919094280738207345286212013785437105719284839188390370277339374240053776809469282830367622133239380721887225311372714517393691695979556792416613628164320591423447990906253208585912984917679007177342245717340989099903668404696871180261186113911932204560153845326469999408869934235372349122327654984169956950579295144324377181629790758291636111547454212083030893111979588816589528199289692990421048433387016650051020220016003638320795511845029049314849590423730146485531359541628146680179216472784429377391721063044184112346025098982218278694276850884379597394424146998863791303066829246847045340821577097731171948454839416518335654116865636183158736876041652072003391993614211812716437939867220919595623793679418151892661023898472942424268175480762638096282327801012820892145581896589519295934868786165883798684826424423820455140065175315032539884538735155242923562091878462263891267636675482582140667552803187389742307320021752930609136699380990880)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1547507725215742118025555009304405632958984061685410838,1556476960050412577033356497260769875979737293941484616,568963797548903444364559070510432318906523558508152698646632700103677659400614612261742669913548340178144,568963797548903444364559070510432318906523558508152698646632700114569353598046502363373615838887904652639,20717166312853955286296154100433081051240181552629337123646113377523381917938947488766991321469716037988261837824143320983667273927601519,2562385146628745712047308857774759313573521880957723453494203743900074353716369315788293718570426648077070133312457125250,568963797548903444366623304440389998328440804807010151453571763011168312959008662961642156221443709447601,312791155594315872084196936150262048137380041663261474839697313533540158979785116895941986735051821380711209217666515,1243916223342564417635555879573030283767351410165090802802739099009339404318739801779816534858809205793706738894254539372504940897316686901915096,312791155594315872084196801691961405833942116679016139276846221937263251734516021010688046652617205031566801822133754,3793088342436948694411853276011010442069782968494814589486732648292113507394022623368527096075100228710192657439926627839]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 15147990888916027332553682235848011959801029598504939459835421996773751536557077195141959807031917496069444293416819284968597557519620503467848345047762107830404344846496416118940906146362020702510783093831051833490619397048529125441905950885452221046584055744089756858965243527343663263952588156424927924441400682031017913792193034261496298676517509309046163981338550480537080758053079165091169698900781230899561801652941283322225747559666850693422005220073625225649740655534164487259127234922312314574202559694377617047108362785721793858270536858108515117607002341534069174097636589873009349322395026441330536099155765196440650244083304904205699028253404049540219227003465253631480718464068507315251867165996650767160258211412353376504921747495867484454287055197775366432042967468123404383775838784993180692102003626596183358548187548065747006552200690618098546704850410930571862604662156112583571157186599145555772518465006912525339402473798438705366834164109857746799641825363375124641015272881516354018003582519696214595058353465734499983309605191326919892621102578689392628008261653737060021887564034360162694312567582839799221418398924011675121824254404369927123736626427829616467777739586524896920137790401011912032983657920267557058418922434492993515049121754164169119465605590937289222541258299920567926410542894109642506786546115583367999034518858199989451181718732512769215428350947725072037238039629269323054094448703487557065362525981577715041042366475281604777578563612859046838030914826654199924781517502691264662890618923854819350611754316426136412020999347699812731674493960224808645277533809987835470129132992429130113447508213170797075048768170766931104844290492176637459188469311756756496772120279398541464193256864450195017120327151004996316194177031193810401039422012318272428111119236031167675971824128035916640219219026071548458748066863702345632078860050872577372906220951086048512559867995361158298100004669599689465516373015209201544492668467294024365413719325655884594109009227381112482007614932382526316315470604076762634431798222346074161233481025560385809447802263728797592550960547480475023771684644529590370884739605947650103424373269895848116597437995518178908782237530285017536469068741872393406812087706385131809013456795533111954782974342709962417107174342180798923886410171738087296725432170233584141007387011732156826521155757821143868039940214223763105255432666555815716368526022476426694381127159771003757399710962179506833381593132959524387225821016005819418921080164150644106585554063578242060971562858756682357485404823515507375384803581169440463208403450026184737580668979811524465698089022152771124977279741060333883721555648739324033808592558289187333953390335616199672083457380489915717998617816259618395873321156629480139029686037952)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [69453588567981377485908089661918007679018989075702233721512780774374065116436417622979979781114801819,255220325698659072159632971591696117632151762087867731655754505935308179807726296210641176202563342265949376983386661990619524772,1861977217104153615140159060061746823747919801808258472959643475359583826873416215338825133733,4660951429520617016234467905621461557807484141188579200962069123121360802810492614604380463871121809588989612,4660951429520617016234468148469901710672535534281715256926698404274887964740306401500377250141296025007140525,559827952420209662079243976437575328824057754998819540920109149380548253612052046856180005426243727158507372928423843366792932672170490323117512269706145511,1089500885405517821086594608896,38182514110632894597135362553134158576880419474785101368364684829106033875261994653494573589630971016168402431747,38182514110635902333957751418447414261253209387302086346474645206734173723998534855518935926000095687239807381252,69453588567981377485974802188802214551094781391575889592781839828376215455883129638860600955319201576,69453588567981377485908089661918007688892819962214379318228348097657278809743054564625527783471296348,568963797548903444367230670075571563816090406777528042240889414300974813397251598300529871055301621428063,38182514110632894597135364046196670942021431296392267327501915535727008866470455019548162332851834766707067563874,169711664805799734523560095842718352582498160359049826370582996086439944499419817223203804828751697419771215127116586052131486640589078900579,312791155594304672538631521722365045458717852462013742232807816029689818900081932548240374976030760175513680583176037,568963797548903444366744706408483200506156745143672031621548362644508865323402443399534904464764620091239,371650791369747977395835942322139225629129561000554206696213235753104571478511746387325262488016317860268467390656993148761386856,68544527687101069706629070968912449667081985543187647235668567333611641053107971944022617078972719404654522380138,69453588567981377486174890919004296936786712053670902297552290361878442350543312344026274843337011051,69453588567981377485908095089893154424137483544431040793366995073147744087193523371323542250790694767,38182514110632894596992761082851013070702518200719662344832463566098466439887943840764816275469943822652813717412,312791155594304672538631521719878307800564939699957834676164326412234913325420208781250526826549613312163824623792064,38182514110632894597000918178696082495186149865717509115742688687364009733681655408288694530137813844770202693613,128983184553478764770150223210364167150795800260591,15991860620635130889443681890759926020912287334344650747325562841425362059219967548817334167577565466593774991901591435934475795747155964,171958756320715009589063479257634111715142643822509203028848879436200083945961854366332369244829968244748750161439672774498037759]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 94522065687371604217922490286619779315926117408303630610483431441299830464098578403675656289347151623744210902552350754655827960613672987058898022778741444003603163564729485712925818411051398039567530078221638724395764954635270953211422558676833997030841861144724663650388410917856995572830108724652935191788770639572194335747086930874399289327651445119224643014523665078370912971072761368267219704437706938677636217505975038623453460763593758696147092013371721258297423871760449277736657744972925776471676573589706003449925271210710610053370779937821789308870108637276623307946838751210280704467559362149439463844316126527168092333724192023573589494719972531544388403409777869768523773613692175033919782887952394246782770064063134431048097703150024570073214222739845456205274686148572368778392410187592146358544121732834389498345555420227300452348882292972926651236614171235910761139418831217437442392964070029414329904900467065435470504735237141403822681395685910075958619354752879054548756472139190579646833450704014894711735538785827511804609772516695165014861732007490712834922391384153049461669020673656921354548987993588196568444878663270806202260782183433394320899326112177483047254144467981405303279653160675890893794355617420889018483052710841571481929753786714280295302100758508487141132715835329594910001472200525355380047275174022840857175696903187957011538358643273227672769151807909503064202067065487881585012190850467697765164469014696180502812146354055431214983605996324519328740614165397434906416252911575202010940710895311427502242835678637763068452545132454084065248495487498462401565778931356513667398091980500586293273743547117807929981055295614176796719684701945882645094412289927564143462832995190058710839686991994683407151897727930419558229560505650813672320420349762752568306133444656133326536532849163357882386401244743213651302054514309808587559643219665951025985118617990348168877682885976641846743367745687439431982068447375257768881955959550502978797217023198417344338310967448101357056272097560690014887263719084596101058294996012077465910143258708864808027474292054013718841489902599633868126184786361715366403684995364565710467911270260729237587507832665957212735634499170054574303292952200816911885455658471904497693074822320997500574896470650718513291657892271820689049979840575029909022708838075999773418799902399349709087918665613567379764667555390710889467977297874171964567624876594889379974849043962985295574400863627168159824684980623167788228687435332782031606600732494286230094080690298393301367595071752647331788984969418785939753804206932784769505809333704195092967706611916820978710808363273377782526113457649967972794616241484508072214741016017673718641263975596629838505306819604937961348308022547653132609461629892092479139794404397625609332603164609734416417692910217008753176591952385779743430810767705275124454851516200569134884439622556055173203078574504183481782772188728135265802256548869382074111660226995076932561320551297907672188169225481765107602862294854130762158713)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [8478221260739914243885264851308350546755247689905057827333103121871834112195671100296732570923188]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 181 s16 12288 (Replay.Compact.unpack 181 12288 3544465421396131669655493849140287193769937621092011485758554705090880525127906372779093798601404348644648403813182120976132495829245656889571754807285615379644260418679620323942634047292834884513587260388095261471367809323564183331089908849540070761287928295740299489419890305452904075924775334095635571849126809743000459922576350975746148314815537288365624656896852411686081491813366850481391703100133017288509102137554657679754335209978922947105412666777701035645656390486707249909581319416284605847673949037588491405086930534457821606325473612956609085329512320192437795403904412231284889260625493974727694387260605263567672349960093525342031344136986608903910991597139506229456475548620325953541099013134754870325165791619488416762092353304794103581525471222816378438980986057509228123492925854659366008383891457572007024255908446867798569982361476070829160435570801941318831800852041254661659603687639789553759982708096837494442906767772794950924240994229)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32570059034764256735894276253376643230822815646324890327313310668170729881608 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12468
  rw [show get s17 12468 = 32570059034764256735894276253376643230822815646324890327313310668170729881608 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32570059034764256735894276253376643230822815646324890327313310668170729881608)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b38 : f 38 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32570059034764256735894276253376643230822815646324890327313310668170729881608 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32570059034764256735894276253376643230822815646324890327313310668170729881608 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=24 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=65 ∨ z.val=77 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=145 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b32,b38,b48,b49,b60,b61,b62,b63,b65,b72,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b12 : total t p u 12 = false := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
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
    exact eq.mpr (j10.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b72 : total t p u 72 = true := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b32 b38 b48 b49 b60 b61 b62 b63 b65 b72 b76 b77 b86 b112 b113 b120 b125 b127
