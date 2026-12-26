import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 8246941245443) (leaf 12644987756547))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4309255)) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 41233498071043))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (leaf 44535522664463)))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 79720028971023)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (leaf 48933971894293))) (.fork (.fork (leaf 64327134912533) (leaf 4243733)) (.fork (leaf 30238650343447) (leaf 47830836387863))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 4210967) (leaf 13745439023113)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (leaf 85214231765019))) (.fork (.fork (leaf 85218258296859) (leaf 85216110829595)) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 29140078370853) (leaf 24741763391493))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 57728185999399) (leaf 57727112241161))) (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 4374825) (leaf 95111044505643)))) (.fork (.fork (.fork (leaf 95110776053797) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 34637770711055) (leaf 747768376060085867642511212558)))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4260143) (leaf 4358447))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 98414008655923) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (leaf 4325683))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99509359501333) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4243765)) (.fork (leaf 4358453) (leaf 34638307680279)))) (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633258007)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 4210999)) (.fork (leaf 35737953558581) (leaf 31339772813353))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 31339772715033))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (leaf 35737953443865)))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 33538661785629)) (.fork (leaf 35738356244527) (leaf 69823350956091))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216672815)) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 55531042021381) (leaf 47834057990151)))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 62129856716879) (leaf 4211023))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (leaf 62128917192721))) (.fork (.fork (leaf 70926084087889) (leaf 48934106603603)) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044)))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 4243797)) (.fork (leaf 47834326425623) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 53332690018391)) (.fork (leaf 4211031) (leaf 53332287348821))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 53332287332377)) (.fork (leaf 52233044189211) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817045) (leaf 53332555767837)) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 69825498701855) (leaf 70927023611999))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 57731273482279))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227497)) (.fork (leaf 891386950410734484999266664520) (leaf 4309353))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 69826572574827) (leaf 69826572574823)))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 69826438094895))) (.fork (.fork (leaf 70927023743087) (leaf 62129856913489)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (leaf 64329148555315))) (.fork (.fork (leaf 64329148440629) (leaf 64328208916533)) (.fork (leaf 69826975260759) (leaf 69826975031351))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 137997233119347)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 4268551)) (.fork (leaf 69826438225983) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))) (.fork (.fork (leaf 4538757) (leaf 965653078595662189055595044870)) (.fork (leaf 4473223) (leaf 4571527))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 114912455172233) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (leaf 4456847))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724))) (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 4473237)) (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 88521223397525) (leaf 121506840682651)))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 88521357615255)) (.fork (leaf 88521357615247) (leaf 105014166282395))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1030033819615609698666218192928) (.fork (leaf 1030033818471898054197563752480) (leaf 4424097))) (.fork (.fork (leaf 4456865) (leaf 4538785)) (.fork (leaf 124805644050563) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 1039938548413022026771641434148) (leaf 4440485))) (.fork (.fork (leaf 4473253) (leaf 100617059360903)) (.fork (leaf 127005875298439) (leaf 129204361732267))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)) (.fork (leaf 4506027) (leaf 95119232770093))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 105015105904783) (leaf 131404458745999))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 102816619602099))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4473269) (leaf 135802505322675))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 136901614297269)) (.fork (leaf 136902151184567) (leaf 136902151184565))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 106115691307167))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1104319288879598739917588643902) (leaf 4555199)) (.fork (leaf 106115691323553) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (leaf 125907840344261))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 114912724066501))) (.fork (.fork (leaf 121510330736837) (leaf 118210990497927)) (.fork (leaf 114912455614661) (leaf 128107132035271)))) (.fork (.fork (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 136904835801289) (leaf 4473289))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4407755))) (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (leaf 4538827)))) (.fork (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))) (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 113813078204559) (leaf 132505178595473)))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (.fork (leaf 120410953392339) (leaf 133605092925651)) (.fork (leaf 1153833264669805403740172337234) (leaf 4407763))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 121510599237781)) (.fork (leaf 121510330671189) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 4473301) (leaf 136905775325399)) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (.fork (leaf 136903762026697) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 138003407855771))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 4563499)) (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473317) (leaf 4588005))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 136905372803303)) (.fork (leaf 132506789404873) (leaf 136904835915977))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 141303956250857) (leaf 130307900334283)) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 132507057873069))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104127639725) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 132507192090799)))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 4506095) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373520496))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 138005287166179)))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641205941))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 141304224751861) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440087)) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (.fork (leaf 136905641238713) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163835)) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4555261))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1876069) (leaf 1908841))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (leaf 2007157))) (.fork (.fork (leaf 2023543) (leaf 2105473)) (.fork (leaf 98416021889041) (leaf 99515533533201)))) (.fork (.fork (.fork (leaf 137998441078801) (leaf 138000722780211)) (.fork (leaf 138000856997941) (leaf 138000991215671))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (leaf 10200743947))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 24 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 12214951990)) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14228217940) (leaf 16107044875)))) (.fork (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912572540))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (leaf 95667175669776))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩,⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 10201751576))) (.fork (.fork (leaf 1204259) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (leaf 13691412556))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16644202616)))) (.fork (.fork (.fork (leaf 16912638076) (leaf 10200834072)) (.fork (leaf 10939990040) (leaf 98966247473176))) (.fork (.fork (leaf 100065759117336) (leaf 105563317338136)) (.fork (leaf 10201096216) (leaf 13087473688))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩,⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩,⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 13422362659)))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (leaf 16107044899))) (.fork (.fork (leaf 16107462768) (leaf 16643981347)) (.fork (leaf 16644333688) (leaf 16912769148))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩,⟨(jointC h 11 0 61 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩,⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 116559910174766) (leaf 131953073193006)))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 105565196386356) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 136351522422836))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 109963377180726))) (.fork (.fork (leaf 112162400469046) (leaf 116560447045686)) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (.fork (leaf 138550679928886) (leaf 109964048269376)) (.fork (leaf 112163071557696) (leaf 116561118134336))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 13422362691))))) :=
  ⟨⟨⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (leaf 16107044931))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 16913031292) (leaf 112163608428616)))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 131954818023496) (leaf 136352864600136))) (.fork (.fork (leaf 138551887888456) (leaf 116561923440716)) (.fork (leaf 117661435084876) (leaf 131955086458956))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩,⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 131955623329876) (leaf 136353669906516))) (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 136355548954736) (leaf 138554572243056)))) (.fork (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2301963))) (.fork (.fork (leaf 2302091) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2482187))))) :=
  ⟨⟨⟨⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2891787) (leaf 3022859))) (.fork (.fork (leaf 3137675) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3678219)))) (.fork (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 18858770448) (leaf 19932512272))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 62 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 23690608656) (leaf 24764350480))) (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 33354285072) (leaf 33891155984)))) (.fork (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2302099) (leaf 2433171))) (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3022995))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3137683) (leaf 3580051)) (.fork (leaf 3596435) (leaf 3678355))) (.fork (.fork (leaf 3842195) (leaf 4071571)) (.fork (leaf 4137107) (leaf 4169875)))) (.fork (.fork (.fork (leaf 18321965080) (leaf 21543190552)) (.fork (leaf 23690674200) (leaf 24764416024))) (.fork (.fork (leaf 30938431512) (leaf 31475302424)) (.fork (leaf 33354350616) (leaf 33891221528))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩,⟨(endpointC h 11 0 47 0 (by decide)),(endpointC h 11 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 41 1 (by decide))⟩,⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159656984) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2301987))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (leaf 2629667)))) (.fork (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3285027))) (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3678243) (leaf 3678371))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071459) (leaf 4071587))) (.fork (.fork (leaf 4137123) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 20738064430)))) (.fork (.fork (.fork (leaf 21543370798) (leaf 23690854446)) (.fork (leaf 26912079918) (leaf 30133305390))) (.fork (.fork (leaf 30938611758) (leaf 33354530862)) (.fork (leaf 34159837230) (leaf 18322194484))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 26912129076) (leaf 30133354548)))) (.fork (.fork (.fork (leaf 30938660916) (leaf 33354580020)) (.fork (leaf 34159886388) (leaf 18322210870))) (.fork (.fork (leaf 19932823606) (leaf 23690919990)) (.fork (leaf 26912145462) (leaf 30133370934))))) :=
  ⟨⟨⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938677302) (leaf 33354596406)) (.fork (leaf 34159902774) (leaf 18322292800))) (.fork (.fork (leaf 19932905536) (leaf 21543518272)) (.fork (leaf 23691001920) (leaf 26912227392)))) (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 33354678336) (leaf 34159984704))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2433091))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2744387) (leaf 2891843)) (.fork (leaf 3022915) (leaf 3285187)))) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (leaf 18322358344))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859229256) (leaf 19932971080)) (.fork (leaf 20872495176) (leaf 21543583816))) (.fork (.fork (leaf 23691067464) (leaf 24764809288)) (.fork (leaf 26912292936) (leaf 29328212040)))) (.fork (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (leaf 33891614792))) (.fork (.fork (leaf 34160050248) (leaf 18322391116)) (.fork (leaf 18859262028) (leaf 19933003852))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 26 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩,⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738310220) (leaf 20872527948)) (.fork (leaf 21543616588) (leaf 23691100236))) (.fork (.fork (leaf 24764842060) (leaf 25704366156)) (.fork (leaf 29328244812) (leaf 30133551180)))) (.fork (.fork (.fork (leaf 33354776652) (leaf 33891647564)) (.fork (leaf 34160083020) (leaf 18322456660))) (.fork (.fork (leaf 19933069396) (leaf 20335722580)) (.fork (leaf 21543682132) (leaf 23691165780))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 26 0 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩,⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩,⟨(endpointC h 37 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 22 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 30133616724) (leaf 30938923092))) (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 19933085782) (leaf 26912407638)))) (.fork (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 33354858582) (leaf 18322686064))) (.fork (.fork (leaf 18859556976) (leaf 19933298800)) (.fork (leaf 20335951984) (leaf 21543911536))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩,⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22886088816) (leaf 23691395184)) (.fork (leaf 26912620656) (leaf 28791668848))) (.fork (.fork (leaf 30133846128) (leaf 30939152496)) (.fork (leaf 33355071600) (leaf 33891942512)))) (.fork (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 18859622520) (leaf 19933364344))) (.fork (.fork (leaf 21543977080) (leaf 23691460728)) (.fork (leaf 24765202552) (leaf 26912686200))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 21 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩,⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 33355137144) (leaf 18322784380))) (.fork (.fork (leaf 18859655292) (leaf 19933397116)) (.fork (leaf 21544009852) (leaf 23691493500)))) (.fork (.fork (.fork (leaf 24765235324) (leaf 26912718972)) (.fork (leaf 28925984892) (leaf 29462855804))) (.fork (.fork (leaf 30670815356) (leaf 30939250812)) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4309255)) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (leaf 44535522664463)))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 79720028971023)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))) (.fork (.fork (leaf 4374801) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (leaf 48933971894293))) (.fork (.fork (leaf 64327134912533) (leaf 4243733)) (.fork (leaf 30238650343447) (leaf 47830836387863))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854))) (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 4210967) (leaf 13745439023113)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (leaf 85214231765019))) (.fork (.fork (leaf 85218258296859) (leaf 85216110829595)) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 29140078370853) (leaf 24741763391493)))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 57728185999399) (leaf 57727112241161))) (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))) (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 4374825) (leaf 95111044505643)))) (.fork (.fork (.fork (leaf 95110776053797) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 34637770711055) (leaf 747768376060085867642511212558)))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4260143) (leaf 4358447))))) (.fork (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 98414008655923) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (.fork (leaf 99509359501333) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4243765)) (.fork (leaf 4358453) (leaf 34638307680279)))) (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633258007)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 4210999)) (.fork (leaf 35737953558581) (leaf 31339772813353))))) (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 31339772715033))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (leaf 35737953443865)))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 33538661785629)) (.fork (leaf 35738356244527) (leaf 69823350956091))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216672815)) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 55531042021381) (leaf 47834057990151)))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 62129856716879) (leaf 4211023)))))) (.fork (.fork (.fork (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (leaf 62128917192721))) (.fork (.fork (leaf 70926084087889) (leaf 48934106603603)) (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044)))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 4243797)) (.fork (leaf 47834326425623) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 53332690018391)) (.fork (leaf 4211031) (leaf 53332287348821))))) (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 53332287332377)) (.fork (leaf 52233044189211) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817045) (leaf 53332555767837)) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 69825498701855) (leaf 70927023611999))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 57731273482279))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227497)) (.fork (leaf 891386950410734484999266664520) (leaf 4309353))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 69826572574827) (leaf 69826572574823)))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 69826438094895))) (.fork (.fork (leaf 70927023743087) (leaf 62129856913489)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)))))) (.fork (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (leaf 64329148555315))) (.fork (.fork (leaf 64329148440629) (leaf 64328208916533)) (.fork (leaf 69826975260759) (leaf 69826975031351))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 137997233119347)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 4268551)) (.fork (leaf 69826438225983) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))) (.fork (.fork (leaf 4538757) (leaf 965653078595662189055595044870)) (.fork (leaf 4473223) (leaf 4571527))))) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 114912455172233) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724))) (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 4473237)) (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 88521223397525) (leaf 121506840682651)))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 88521357615255)) (.fork (leaf 88521357615247) (leaf 105014166282395))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030033819615609698666218192928) (.fork (leaf 1030033818471898054197563752480) (leaf 4424097))) (.fork (.fork (leaf 4456865) (leaf 4538785)) (.fork (leaf 124805644050563) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 1039938548413022026771641434148) (leaf 4440485))) (.fork (.fork (leaf 4473253) (leaf 100617059360903)) (.fork (leaf 127005875298439) (leaf 129204361732267))))) (.fork (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)) (.fork (leaf 4506027) (leaf 95119232770093))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 105015105904783) (leaf 131404458745999))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 102816619602099))))) (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4473269) (leaf 135802505322675))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084492905179650891422031331382) (leaf 4407735))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 136901614297269)) (.fork (leaf 136902151184567) (leaf 136902151184565))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 106115691307167))))) (.fork (.fork (.fork (.fork (leaf 1104319288879598739917588643902) (leaf 4555199)) (.fork (leaf 106115691323553) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 114912724066501))) (.fork (.fork (leaf 121510330736837) (leaf 118210990497927)) (.fork (leaf 114912455614661) (leaf 128107132035271)))) (.fork (.fork (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 136904835801289) (leaf 4473289))))) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4407755))) (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (leaf 4538827)))) (.fork (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))) (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 113813078204559) (leaf 132505178595473)))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (.fork (leaf 120410953392339) (leaf 133605092925651)) (.fork (leaf 1153833264669805403740172337234) (leaf 4407763))))) (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 121510599237781)) (.fork (leaf 121510330671189) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 4473301) (leaf 136905775325399)) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (.fork (leaf 136903762026697) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 4563499)) (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473317) (leaf 4588005))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 136905372803303)) (.fork (leaf 132506789404873) (leaf 136904835915977))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 141303956250857) (leaf 130307900334283)) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (leaf 132507057873069))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104127639725) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 132507192090799)))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 4506095) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 138005287166179)))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641205941)))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 141304224751861) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440087)) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (.fork (leaf 136905641238713) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))))) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163835)) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4555261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))))) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1876069) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (leaf 2007157))) (.fork (.fork (leaf 2023543) (leaf 2105473)) (.fork (leaf 98416021889041) (leaf 99515533533201)))) (.fork (.fork (.fork (leaf 137998441078801) (leaf 138000722780211)) (.fork (leaf 138000856997941) (leaf 138000991215671))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (leaf 10200743947))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 12214951990)) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14228217940) (leaf 16107044875)))) (.fork (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912572540))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (leaf 95667175669776))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 10201751576))) (.fork (.fork (leaf 1204259) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526))))) (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (leaf 13691412556))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16644202616)))) (.fork (.fork (.fork (leaf 16912638076) (leaf 10200834072)) (.fork (leaf 10939990040) (leaf 98966247473176))) (.fork (.fork (leaf 100065759117336) (leaf 105563317338136)) (.fork (leaf 10201096216) (leaf 13087473688)))))) (.fork (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 13422362659)))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (leaf 16107044899))) (.fork (.fork (leaf 16107462768) (leaf 16643981347)) (.fork (leaf 16644333688) (leaf 16912769148))))) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 116559910174766) (leaf 131953073193006)))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 105565196386356) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 136351522422836))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 109963377180726))) (.fork (.fork (leaf 112162400469046) (leaf 116560447045686)) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (.fork (leaf 138550679928886) (leaf 109964048269376)) (.fork (leaf 112163071557696) (leaf 116561118134336))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 13422362691))))) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (leaf 16107044931))) (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 16913031292) (leaf 112163608428616)))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 131954818023496) (leaf 136352864600136))) (.fork (.fork (leaf 138551887888456) (leaf 116561923440716)) (.fork (leaf 117661435084876) (leaf 131955086458956)))))) (.fork (.fork (.fork (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 131955623329876) (leaf 136353669906516))) (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 136355548954736) (leaf 138554572243056)))) (.fork (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2301963))) (.fork (.fork (leaf 2302091) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2482187))))) (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2891787) (leaf 3022859))) (.fork (.fork (leaf 3137675) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3678219)))) (.fork (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 18858770448) (leaf 19932512272))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 23690608656) (leaf 24764350480))) (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 33354285072) (leaf 33891155984)))) (.fork (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2302099) (leaf 2433171))) (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 2891923) (leaf 3022995))))) (.fork (.fork (.fork (.fork (leaf 3137683) (leaf 3580051)) (.fork (leaf 3596435) (leaf 3678355))) (.fork (.fork (leaf 3842195) (leaf 4071571)) (.fork (leaf 4137107) (leaf 4169875)))) (.fork (.fork (.fork (leaf 18321965080) (leaf 21543190552)) (.fork (leaf 23690674200) (leaf 24764416024))) (.fork (.fork (leaf 30938431512) (leaf 31475302424)) (.fork (leaf 33354350616) (leaf 33891221528)))))) (.fork (.fork (.fork (.fork (.fork (leaf 34159656984) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2301987))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (leaf 2629667)))) (.fork (.fork (.fork (leaf 2629795) (leaf 2891811)) (.fork (leaf 3022883) (leaf 3285027))) (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3678243) (leaf 3678371))))) (.fork (.fork (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071459) (leaf 4071587))) (.fork (.fork (leaf 4137123) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 20738064430)))) (.fork (.fork (.fork (leaf 21543370798) (leaf 23690854446)) (.fork (leaf 26912079918) (leaf 30133305390))) (.fork (.fork (leaf 30938611758) (leaf 33354530862)) (.fork (leaf 34159837230) (leaf 18322194484)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 26912129076) (leaf 30133354548)))) (.fork (.fork (.fork (leaf 30938660916) (leaf 33354580020)) (.fork (leaf 34159886388) (leaf 18322210870))) (.fork (.fork (leaf 19932823606) (leaf 23690919990)) (.fork (leaf 26912145462) (leaf 30133370934))))) (.fork (.fork (.fork (.fork (leaf 30938677302) (leaf 33354596406)) (.fork (leaf 34159902774) (leaf 18322292800))) (.fork (.fork (leaf 19932905536) (leaf 21543518272)) (.fork (leaf 23691001920) (leaf 26912227392)))) (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 33354678336) (leaf 34159984704))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2433091)))))) (.fork (.fork (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2744387) (leaf 2891843)) (.fork (leaf 3022915) (leaf 3285187)))) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (leaf 18322358344))))) (.fork (.fork (.fork (.fork (leaf 18859229256) (leaf 19932971080)) (.fork (leaf 20872495176) (leaf 21543583816))) (.fork (.fork (leaf 23691067464) (leaf 24764809288)) (.fork (leaf 26912292936) (leaf 29328212040)))) (.fork (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (leaf 33891614792))) (.fork (.fork (leaf 34160050248) (leaf 18322391116)) (.fork (leaf 18859262028) (leaf 19933003852))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20738310220) (leaf 20872527948)) (.fork (leaf 21543616588) (leaf 23691100236))) (.fork (.fork (leaf 24764842060) (leaf 25704366156)) (.fork (leaf 29328244812) (leaf 30133551180)))) (.fork (.fork (.fork (leaf 33354776652) (leaf 33891647564)) (.fork (leaf 34160083020) (leaf 18322456660))) (.fork (.fork (leaf 19933069396) (leaf 20335722580)) (.fork (leaf 21543682132) (leaf 23691165780))))) (.fork (.fork (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 30133616724) (leaf 30938923092))) (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 19933085782) (leaf 26912407638)))) (.fork (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 33354858582) (leaf 18322686064))) (.fork (.fork (leaf 18859556976) (leaf 19933298800)) (.fork (leaf 20335951984) (leaf 21543911536)))))) (.fork (.fork (.fork (.fork (.fork (leaf 22886088816) (leaf 23691395184)) (.fork (leaf 26912620656) (leaf 28791668848))) (.fork (.fork (leaf 30133846128) (leaf 30939152496)) (.fork (leaf 33355071600) (leaf 33891942512)))) (.fork (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 18859622520) (leaf 19933364344))) (.fork (.fork (leaf 21543977080) (leaf 23691460728)) (.fork (leaf 24765202552) (leaf 26912686200))))) (.fork (.fork (.fork (.fork (leaf 30133911672) (leaf 30939218040)) (.fork (leaf 33355137144) (leaf 18322784380))) (.fork (.fork (leaf 18859655292) (leaf 19933397116)) (.fork (leaf 21544009852) (leaf 23691493500)))) (.fork (.fork (.fork (leaf 24765235324) (leaf 26912718972)) (.fork (leaf 28925984892) (leaf 29462855804))) (.fork (.fork (leaf 30670815356) (leaf 30939250812)) (.fork (leaf 33355169916) (leaf 33892040828)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290172303541414093430067200,43893531317140859200334999466348546,244597423605448176702958263867608043540,20771693305280312827445610525757464,200727545178449032575217684647669960731,186104251986542214890497141950568992797,22717804197570936019325552790081569,180786690887057399296261375476134842412,4536095224758256227553485590573,32886730854116157514563312765433374896712696565809,334986226631124635566015799560618381362,233962301564917945434038904102987534388,20771485298707993333381199440646203,180781498580256658232740009300354928701,43567269502090665129625028923592767,186104251986542214742670987781759832215,20203191553824763773782839824879775,196739373710084838569004015051107209390,244597423595527730689204753130610757808,180786691055417244786412825285314744497,233962301555033768375663631139632320692,3169205089899514502266808701109,334986226631124635566015735788138664118,204715715240452891677689824394535899319,145237708984,110339657914,3644650234838908657026756776123,337644439194149424428049649083057311934,3644650234838908665822849798335,41216362200273177183272971102195906,337644682622678749505226878858565652676,24989711405599679413259709092335814,147387617479,111951057097,258732558926366215664046282,149531234507,146314006732,139865002189,29856826167367962444069992996016334,129667797200,3644632100508856551023087980753,232140323415797669238149332,233962301564917945434128989302559871189,37929982867170267762906,212692057929625910616795628322530791644,329668097554835392535778668967513034973,25962752021863400093065536457969903,212692057335377215059369014069516308721,1644360053834124851057981014944967000494340,186104251986504735976065453041321021701,196739374185455023761037313553412002059,24016036828635119678110564402598158,124841732332951332191413287792208986728828261177228480571225083743195091156314056122536293,517872515858467204644427230434180369806347988005327219,186104252075671479867369263687937560948,124843250391325987305488962013293605172436100767065755145145766229687179152304948497191293,1455991583324412678557061615999,25680516146490880004480,43162096766047774152942870219264385,24989711368122979023220606944547203,186104251986539797038821883895201075588,751328401830199965595201289394025873053751355124289940,69453588498695294646734003581015966797589355031978684695212314079449269889763790147819907861962658293,43242750948432238402841872903016951,4660951424870906705887600290493913497647939554691585662506281150075712375203521873245894004490487715795669500,70000401249181606376128908726451944729026772829037762758588396316116458185855830968047375900431454719]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9016486687726932361752683031521371850682878325889212373149030101419630561175099758616599160702444984907744788490205653701517939374209294142663975348650243703295841619307744340343802052683816819376581644473498038322658331355109921393092029400837913799877710181765184500864027229323176250705087462364695086460635290769338010053216539030823925957115702014278982078275578712580272350576844586212468602480368769425166826473191570333016851810931330338947776863249086151065193652257463534230215159440667701904100022297922255954845776687917894160316601653747112985203454129593544695448187189196081903430098812276807531130556824980354020776979134544231719733030378168665159840222052308794048170520384443675011656220745313154196409322186532533591732382058209660215447381151229645836929565243464249213321106056705525460980074309596585188495606312093257462933108526022650238606318003683571952478579601224376107827606828756390988803985799623163327702882815395186620995979598439137983420436060488076470847985165713033098580668363691063768724131813062877204441072737536741997637612962203846761118448996389462366427058984675005891547364460410013852169902809600025981410067331804329027146208206786672577273841273415285885167129515553780635356871523437143862767152269251867185601910266859732241053181264316194955691460791608243902243868311558081903194965413258807379126904615934809575648534972584910096424484611611107296020151105012224019452612492989685779990654252988438159446279237476788004349664310974063612669972148895019777464995133727027096343465045909643738301173496767189699417772193990875557309270963946042688963732653160648170044039956649637409143780069980654050232724321737329480843678386912806614537060698992189627531137734771088100236270260269742801446322324366567349819939698979205915224230936526337812828471738926823000132952755642122671045649659750039488754582174906020431686939444765888104728494015653183860895740949921148326721783303425198414510592887821328525078445080901220852270261837260328488268475185749538078083903273139665270529757792766486399464708555035786679247005512667161627864316675561185500646088152298653486663373081119182373802109565838370076288580729857266333172225524369913653826749315995831228423477398095322106875730570018193864663597943822303617808363153486801390834628417559977575825601601033227577628580107631716619764630161960474899074834077627658745823228390139729871319460136233576959288452661995875691011048375761473079267841507227951880028678497376612466340822097453233960405958578399992037912140290943155707591909030358133218258389295658922496199356031649019817743592598554057769909799955637426385806606868278522266929491113147622933668607344014808675857081816071099050508027167486918400075276954919237880871523391569618542308906154275872104751006459574321760450062769498692141286869923354296700151488031355564630340788519649546342502061455772093060855229296028515863380419757482955005076529307931931734221806872109609542888206634391316865880252886131967647894326799255354161132188855317380134607480807892679408515492983619388974747341110230041670448597797496155319293595313011596394495050399539106259225646583755915555985708091359245347427456651150)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [212690516010896621932307325074059301476,1644360053834124907879560590187592115753577,2911758290802637286683556647530,148459852395,171958756149226392298965254820088252838121587056353664457143244020496149486578784730651169492162081582570370534325493942045479533,2341300881777161219535163002771723456516718,311059879228909325849004238567654429296,1393962082617527843616429619147690730066559,42594189297145527381072347183256193,60728577971625104148706735696783896245181049632334169209180314308408566077138179759779892903468285440546369016450,685879352870063951998600612621647070558941806046215184850300378413866336495174304796804317530659674312433353223148171,44542568424457712653901311507501710,41945152189828673927506035142103698,334986226591504507170974256626002563731,94535416946567029599937505743076974690160442914867805568896722428613467618475148130321579195433345794091710369657739026732953166477493637780,180789044280355618935748326188212556438,3268289863133308068728265839255,676028851320965332195530852596611167107671871228598823183313305062804906052300002143950750966938445402231696225571481,565210708893605859410996052314957253280885104530414754429708729863363813569964097299348127125074620162463055002833562,24502874109260193320881697697501853,1481004570367263352856031381048371540398751,671103600546416028856182064114592084873590773494014577189802731144481613732552105699324542018658382615730186428191394,25962752096817538833002882751959717,42837340469862738669863241236419242,43486615319706200879726026239840940,674797538627328011282333224123980548667816999050620712814922883651129650148629969194144629480053843457055807802282672,679722789401877321183868104136498500393451966459428893648416420326660365370067120520571412761914457912156636301071025,138791064251,138791326396,138792374973,138790277822,138790802111,138791981760,138792112833,41944676733798531495709248820712130,41944914447302065171209562179834563,139863954117,139866051270,42269195287456958222492404841288391,145237971656,145238627017,145238889162,666178349771866712392461092571575263656401936410982461516326231711743475609425699491097184403217216492030039227994827,666178349771866718954647184102074133147955806085206396356309194468950898511114954372897758736797768160629357929403084,43893452030941640426186517068976845,146312368847,146312434384,44217911156223740985226772157174481,140937827026,140938351315,142011306709,142014190294,142014452439,42918232394773811676058716882440920,143087669977,143085310682,143085048539,43242988661935772078342186262139612,144159052509,144158790366,144159576799,144160363232,147385389793,147386438370,147386045155,147384341222,44542429709882167712009928177750760,148457951977,148461097706,148459786987,148459918061,148461032174,680954102095514642097065732609129118833306838637407004016806841738335621273737153470377534248799059857332524724359919,44867086978116139380684467528078064,44867007691916920606535985130705649,149531693810,149532218099,149533659893,150607008503,150605435640,690804603644613268462321584164663891776130643129247300523776877846604474618300711005031675146100840436133500423344891,42269848960903835281478738002481916,42918905877679464124297081197400829,44542112777886345611356556604084990,45191149885203199064922868645237503,44542132587345121000604190248211200,45515688248320401180953658309939969,19148456740462739700920832449975042,44217990394058842542234905365320451,44867027501375695995801217406472964,159526507950930367488157768059916391173,45435014256477161523720047385776902,44542588233916488025066368329192199,25963197756440607443559670334100232,40242836246231619887554211526120201,60728577971625103080713217736328855047670196547558111907828053130082181103617375848670030013148010429065325548298,37159692081219635016118158491751179,4700814522360688444769508355163899878102170624380091542588117602507701046246830868710913938515659552588822902127227671308,2931508511770125558515583161101,29857420399139886651724736125899534,32291636424574613711617968346075919,3169281252668908119266956415760,3169281252668872081673844429585,3644650234838872628229737812754,4912455596463784758257938600724,29856974740725743914825768683082517,3307908780684086572792720855830,2753282622960706511864854680343,2733473164185317259833700913944,2931567749578026538715247285017,2931509719957967308410813944602,3565412400770423373424914338587,4912455596463820795851050586908,4912437462133768681051288769309,4892646137688395506226247963422,4437086614293820249297305211679,3644650234838908665829293298464,3644650234838908665829292249889,3307908780684086572792722690851,2931567749577900431328611144484,2931567749578026538715785073445,2931567749578026538715784155942,2931567748397308810611199841063,29856826167367962444069992995918632,24014927634359034497631122274652969,28559851265248772635984480359682858,25962603507745050016945417319617323,3644649025913053013600563106604,40242687689799242252902669551702829,36348613544294680262278551577203502,40242836246231324739633639013782319,24015403004544226530929624579445552,24015492193046716318264766279848753,29858083935000943687647064321692466,171958756250102919645625379688632816041734317354873070051950923603455109455427163074143107773958710082075375168889197284921807668,4549711394572603867728902718383357571207631670,35374939035030261663501614721930040,354244615838900883189965544579389297466,28559851377683448706738262461387581,108163253709872121097190598311940256327146248868674,27098557114181036642074973939635011,5527941436435071068426788217211232110366004654305821000885597712850140539633613440958681634949935023494384300486178214725,29856974723800339718400574065513287,305740289611161948329642283204863234889,305740289611161949215212099532488086347,2504635087292160627064355110713220795863885,244591987919657472651178308204752180046,212690516020836410021178806148493480783,212690516020761455292052988652118086480,364893450828653913605018805230894125905,5538028350021348017029743839995472416130358562276384887092724614071620200593877655835709482472498533492133776228828156754,13470597561009150779875443102776468853170017107,5659071313056671857169865051183113597739563521315254739256661771409463057875917086833974108407504994340691737415050695509,285799435537612702230394078295844393814,2880193821469335973430541766318724724396887,37240900967143111301280301044536152,233962301564954213651349218352329397081,372204367015233805325378681560091399004,28559851377683448706725066174370653,2373971972710146969380657314727730106438494,334986226631124635565961729976810869601,11106778459664890910575025910906120530865951593,119642852593410636267825210153010729838,204715715834672574343773432228915319663,24015403003335005581428613681812338,334986226631124635566015755579347964787,337644682622694467902191211262225814389,37159860451945310204367207345001335,11280538137644487117459915507465246349910508161107757503352,303084186616800300898129499820508058491,212690516010896621932289288684243522437,372204042546194121397460360335843201927,24014927625896553688260121381278600,305742966938750860027394045231904461711,1481023850745019875295676635358312045745048,180786690887019922300633359198328099738,24014927634359181999515117696553884,41216362206313673940457628393935836,312791155282368692671794454701361199730393448290959242405927781643633117967509135118193428383831092171959930544296930,2562387610756943354388858095132465887724029673207182441732826817996050125322154465717492088746837380000761046563408679908,7405832655303098032860191661111268814701209764465127920613,20991059100247362286138317759826199863347921278343636040471323028047368225827662755449248402442160880593327292736297991508967,353595011675925481313622101479824364520,40891873363221060705815666282468336,4660951429247210675636591779340143790219009241682450734122475370499113556758420951086011110126602217135903737,337644682622694467901488632115015619578,305741587804222453913786439643521487867,341258444614200906683808091031364788934652587824747517,2931567749430452586125570872319]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 26161221730813260708807930821396083341989777897151970465160004749103910620191193638831097932725461887745330588641426621955542706571186698378275269068591256556873538624526413215830686052936389327902576478697979305719000953411371730866081753259123785318247079338612161797514871806837409756103004566078211050263986921614966947222642572040042776154836765583464252505670405591385346175043143075657833630287575755707358663629530485995453185982279805822242942762307948289771731055170257431257434995303849876647591819312342220370282303658202077606488059724933853650228799396808565130801790901378633804203737391591702737400256813398193466604725979926780660545991353750183895771361692106160987240361445400231010244905400098496549648239637655192918144779283795614103979072237383640829391984726774540270822731531212909751190596183152468281583589713099459791853238901804761158498852556248548527231513393085242353197144496394164019272357090627787040789038370807141077469838424031380231718403838612425533258399373325180460755209948988841349196812107378963424018218029663345601629623597835003959894419134906807190646384387663265896177674579691169566360836340415547681035874755776829814557107329253661397527046399926929863850802039734418951892877824205846198158758081170071032391898215847393253950965418962243301020921243484733683738835715129571983997017246879913650244318236792367001908202833464933105584737480553128972606615163048916966584723983734225621273583665101145874967150923627205886764889488698365996459310593100708339475927238944449900750441664347200808300228144549664421907137120628910351617943342118739909635726203492088011204523680846805034504640085342415760870439504468601721060783700127256501260632624813965226287124155942173014661745168878222633425773382545825782505052655734689459192794488643483068201243416737155497276730833209093121942260786754167801472002381262877225953435601764175017053555960479824687268104260706829422730246974105145279852522022668265764559682665686871086122736593372025603938399226387893000595323101939458129262237411556916917649530071471144802039600157508234411208338040798739637427196586262826181814859692093326526174188220881485356359916487683998583856371022184023311421295601209294755435588887410032267181115557518568313749428867885958490242753685220448089089585307206261364216912372255721639118468153872073381549041331479357937260505831425319479248438498778190419165926635709679722921984134467094213561428422453331189649243885824385313941605455949369086218833419792868860160820227093002172001859298961971122803306994184587311838886548820227501410805972975531699365116296645880702510401796063715585852402889981177594506865820929370017030522580102532397192576005039794803778915486463481610732020478333483094068376494262375809612118101849150400711704638276154913840860498291264852815315455910865915026848138849705028883537550351765650041941787916637742934847974256591901149698827514101129141977662215359981150401283763395307739165702119293132609236785077382813929538927633039674204635426761594771861383042815642663153878427144247293596335288493355341000234438254652720768987411598210163680405698524201166596063908166571180098102157013401448621606399643381906302237324316663887873582586959942279976047497717024047780072857964769106157154484486155005156533529477000473029857101329423133432678331991473637342279520915386990307275075748379880149459478542637883419420153477017269763903406822630834413185294735055025415193858100285066073820769460593278732562515789769546180909637728759715056817911114143137682871201251436678135199711183361024058095485961682442320455586027507955633095829836665371400355540937367890151601362407092537168334223685535270795216349470825174058922515059258120116697116802002859150587218147477705642919958556157747556710577871989995351317387734095209673909301019520)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [7413156490676892596277677697353902051697034625752677414665762966961139308605739744115085566261179915314500609,36348613544294680244259755021210628,233962301564917944548577176378059789318,45191318289781158529746954191279112,2901980534962489597410538748409165874566153,37322139518890043049210806425490443,36348613544294532688325962169226253,2931567749430542671314674816015,2765985240045063563448456260643141984326672,36348613611995264138558122063565841,4912455596463820727671933408276,334986226591469448026535107444248155157,25962128096456232452716146101064731,200727545178486508242608070025156170782,334986226591506929154738201590283113506,40242806545342526317202417183527988,334985658634503496390561780943600489548,69453588510942875082615774577074479973076303656613031344709427011162386157971766081259682332307199055,204715715527663444600999124053932512336,41945340308347576014570147870250065,88431287059663199562113333663126607758584455468114,44867176101329992963947236874851412,44866938387828230500183356050052181,99064255574,5358087406120805716087221326936,19148842992262549350840910433326169,2814859607507293618933214021940750292456538,446096283949101959950210141,36429713539850698912568583945589856,1030085803425866628615685379171,52093929536524157817960,171958756250106614485766826045040857175212413878967621846926257159794022261115821398454890701154477665754041846839209075440456809,19148843016445345784024781799429228,11539956780027597666001906927261927741533856263702107485885273695845602048808053342149360535294788048771173226023085543054634409063978093,28559851264039846780347651235779695,7405832655303098032828287592915445133960321717188369290353,289791500574969112473386972039515608179,289791500535351403996074101564446774389,9024387452232821558911250618473614195940164889310489744506,128983942544662694295178733459481759675131256476799,180791640716103037802978328794078909569,269408099157023010857464874322448136472502234062623877,2765985240045132897769147393483157471630470,25962128096455789640779783964759176,269415772397458143863466829732639541073837354066744458,334986226591504509679803576414528869515,334986226631124635565997741180838483086,40242836260739172444772137492321423,186104251986539796595883853344057595025,200727545634048443732645679314963469459,40242687689799242252957645939315861,344805736732530968753726919026649227914171311536216526272067944897225792340274285893533605355814000582361791821091992,24015403000916416018380011912565913,3169205089899388377286107468955,24014917728420868575359661779752092,24214367870084868377240231039270338708130163625235276777486091303180335263967932977451758995264985871466927581343673221486014632621610145,354244615769565360657607717522465985699,344805736732530968753726919026649227914171311536216526272067944900218947693527975070014751893216948242645938688070820,24016086405474498940258565040116902,4437078158896686718790319641777,204317183291583577000568962367512201992020297115909379122769766338275344861337119003292114917372806189320736791825478026958019982066196780211,24014927634359181999515119844037817,25962752021862366931282223063635132,212690516020836410021160769758677701821,344805736732530968753726919026649227914171311536216526272067944900218947693527981051540732925338376273748915346576576,1377018814961397298710094143134070100016189727008232641,11280538132163766671033091220603819863560642821651993859267,24014917718748576448615305640973508,3644650234838872628229469377734,196739779833647096794409754901029819592,40242766921589124199874298682840266,24014927625896258540359344638301388,25963197680277837977869680838186191,269408099157033899893044085076450046244453651451057361,344805736732530968753726919026649227914171311536216526272067944900218947693527974405400754000759011754713611528934612,32453885800303577860326058170488024,344805736732530968753726919026649227914171311536216526272067944900218947693527967758936167384793024993679267114095833,350936555684355638941192705867319153883,29856974740725743986942745207379164,36348613611995264102518327780742365,24015403004542750683297541253534952,337644682622688419878622027969315345641,24014927634358739277657348667315434,24014927634359919941346655232824555,180789044280397931634582743388680099053,289791906767859638938543304787067802863,24014897915335315691232747059418353,24014917721167018437698118224188658,212690516020836410021178788556307436787,212690516010915964745421141548668556532,334986226631124637631780853866942960886,110694208044874060856719141474827282200079530758051557086198851896936571097443896165552523761667667592364085233882591323491701527518860716005604968207610,22124680539817591831485038769703506774580434171,37321971167507476194809173950993661,2341309521597240974910751986740209737209087,5527941436435071068426788217243824685987356431686116131900147763426964033932268420968859882139605124290597687785112573185,11280538133259982205459231384879482356524236259778277807362,305741993452420571576293064305409398022,334986226631124637632033121417578681608,351586159847331051444157930458828608777,353583896776796470836774495817057768715,289791500574969112473224703885473125645,1408687486448392713068984534488268707564249203841618758798029508826289488135241609750187156641769531999420513948391039446448739554574,344805736732530968753726919026649227914171311536216526272067944897225792340274285894344941364922394903883879165302032,180786691055417244786412825283704100113,359053624936848659371365652,41468604950067456087321,233962301564917944991317048532981880091,2703702151933648721566110946588,24015403004542750683273349849847069,2703962104782417766923493152031,395289557171661395245761133671292003202741835558728043567627660147547117487212021603276256642886746341619815227168036,3039017943678098689529835886221304208979371212292989795831696763648270084992231301664893611523139072839482336876512131180896958125354,25962752021862366931282220647486764,233962302485981605241017516099589641517,29856964820279730161315023364265263,6204287333173900572997183332727814163520818177712673002804,233962301555033768375591571344690517301,233962301555033768375573552548134524214,29856964820279139865504664390112567,29856964820280025435358374872519992,2824648595312893696030530920666310475072891384104685783220780604622611579533805414987318213449948459764549240439500281182,2931567749135250637747737105765,40891843652660117082052339804411377,312791456391284432074672837378029080619925623770805263107967952518291689408567029915608647514737829932158418424010229,233962301555033768375699659921885271543,57142356639402910735226382877488683074150516975544889671890586581412208637547624791554339233527158544155931201597320682523392510272136307051952140491988133438658047]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2637364905808806757586078566128253889634853465350240406624341776531045125438374069904803081729502594997087159360120810725982315049095610918454874083803265424131489961379193511933213201106610542876389459196956057221116309524702025108640784641707028992923097262094382723939818631045797775612615157121397312725750266033381009137775363476632126436667985047049846118075833300713626998963358889212964742253293314263069434108131472557200959882468362784577505113817378440716571070448757387730919899171886445603793670963553746377457141985255740105167840030601345519758390139551124978976923951966598367726453348779550018326339249218735239964483861100480492427856801631748022021475327138398376049608282145393045514018545595294492232782875557364513175320241571467988498071665558730386773908323292847570377157001911504155928580455959077249275547456856890256409658645369712294822184184884793675789118448891287185308455358926815373177383333985657125421808440105436304924996209724997763014274469471765519160239277056948200015534305207058704912737703709240226931763080799500960016543019087484857435888432776375076538981565326129605152856924071704780362750296977428271846788422832095990392118090097994215011745116972471208848010712814160414063162131816645651280936481517300796779165219386202651559195642406524001593332173386573674432913454185794246909335413845696289257946125261325355670760991886871588441449121757638174070513105414298383317964003107903754258962333082986655336085315846966604119032704618531429693076968485887779218012625080417905775063239281788730417500077377949002639524109524809705534489703261478897341179584577245023425488408332609338284574582078448892671466386771772250711855796445127902113366199747453720918596265113008416197490437894624423639244277503097388376191070218261447905523694198219054758303692674665279712681053405469684941639453457091026508779292252849442856858069834905706916502012372263513840159571469880177727984716713743182602222085997098359413436423684635929207303955490124110481680964034835000478071835131006512506885612971998050832598508837269086449728022301729732234901022646566770817724155776241814027781104347193288936930560551395560826720735539261622639703786295524276478573413936075226911167015275869351832495311301984837713166650716925661420567652104822798943561509519312174935926340349717942491160641151811003944898411706291570027132231261829691904990494585208652464881017385673575161322056697315372431499490201798187875894002658847711101933866888772346426607221299407152746511243364196424944441319182527778361273454747975645074090013725972128986229664952224420007512234862927074195969050942275726529395988658496975882335833114759818798209239842585006182852712996913622130947897921668341364162080487252278748270545451413504849130531933794660626119627282791337031133676372302663763833736357445705071597354216132641622248725291239066000606312448997486604033274292961489371488351046981920807807075676967370125460784009054436652818465549836342979015682165200090818717980252029186052586921269449569462636797490475543615122135548308923159867523877875659764311862327866854508525995777343097881306911415405537370010579144177472757134553056815609375604927214966782040649731738114154505567662304410226670605876427357597495396010795974940912696900534635214212330613448160790634899747005202996633361377687260262)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [42090544034732784271695180545245267079366615177760806429695794054106382035371936712247231274857702141368373188113,344805736732530968753726919026649227914171311536216526272067944897225792340274285228919607463356064220530254228330009,253903155390880393044860584262595712598,233962301564954213651295159763369727639,200727545336963393126781705927613781660,233962301564954213651421278132505646775,204715715834672573900997489475398571704,29857420400348812579478538015905465,22068687851210498055109441380161214,334986226591490000208712833665045632703,334986226591490000208748862462601467584,24461895493834511054916896928133194784126046161062509799315234433682378692755362692435063209701001469040557865547177000015555,35537218121318102841946314344470213,233962301564954213651331188547771995846,196739779358268448826455222215275452103,40242806535669791036232736749164232,233962301555033768375663628940072195785,233962301564954213651349200747257960139,40242836246230734389795478748698316,24014927624687332720740317417150158,904041075565377933208449875214025093337189220350170834,116933333969600480352173641170382078465030152787667,27748455833809861944499745350948565,116933333969600480352173627871164810813612474242775,244591987919657472651088113057506957017,40242806545342525884841459793172186,4912451970867007538901256017629,4912447133983083493446827644639,289792231296310772607553017854593472224,212690516010915964745421159140854601453,354244615838900884223001227105633670894,334985658634503496242735626774791329519,35537218121317955232211248051066653,28559851265248772599962280142051103,69453588510942876964665197673369526174255561887368616117925839979643325848173350928726099562154006304,108524213413721979672592350405842613943800015460137,679722789401877321184101780687455795585064842444818745786116966079864507315855487775053534406138581963662558215903073,365741960554320992973236695008259549295146206009722568999935176150004159547966723440863769672090600396599988649564022,3061200655156341463227179279102339809624483910512352686545699350849595602430041828071429382825702257187956798658251054964108653860755,5568342037677457761713962539468903164856193390497553101160667288841470478100829330769779016910608423815119562108508936085,850780496270947030184693008998123726528879874283497432058440030103,13247584645232411431826389220323778929438594977,305741587804222453913786512211288922020,200727545010051708318298544116743772069,83125069011206894992802021305099832694612184496446947245096259809020089140589020751048487863535640243706534139816,359057019408000589192337324,3061330624048253376424473642633654329487925205423200880743499597651233717651403415557303473720634033604675337688213366866068595906481,373697586377128820562569859196060038604897773520574126837125079234063139331135999363727731737919726418405485896604927307926312901,24544265228948736638188771785447429944288437202060981902636005538770696683830801506659102238643497009212561815496019538974668,95279745238762772169549864005755345859990517802438617898086250720913480599116883746814394450769171200041216820184940533629030681835066202066,5449921675389491555619987235663093965472577855343390923953286942277029474450272321898805250770714585186015189,839573181460862212729408788829916900100970838550716000961512287885759439672748770997712796195582246161346309863265919334684710924892106448013034194651639136488036620488007684232866114640921335807]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 92176697895405612163078891434417827006517201023865451980688257044387097999168814267891961604441402732543671436523008855933802948328212679787415379810120411709387550583893117283073517846309938244646841167172903134972865849399950993955472371737347681489074896432188278686415494026487350667875057814752774557993227807178927108280789447855700590226216238731363215272683224907912521366334533131564982791002437501976519092469890511011763671799575035932812258025325481951255900412827586242679608208996904985079158577789221092477892828816171940576760267264542062908574437975562958772507612940095973007827275703037286127448892496002170818382430623652727172703775399604207760796494537520567797927537519731426144276160106052040407847778408365225044699233471886657733649699648101962657145032929780896929527888940764287190474583736903532863177287639926935024289717650387604278643937351001546386955446983730731977071576043316303768307050883103310497698367521701836202937396093218716510731689449398757133212108504013633042245294336260847918176478841291815066321998930243792599104440134192358676417390992744536426783237250776222059436972698070557851381818331158796077350246910253348600187034322555266792393236179689757250455769152118197841691537939715127510946083622988230421184495407939199249674995589185329290429294628518754300853394508965256340594790353563617667296907963018849751145767662675548244160037802502550176289519963247416994400920454784795897607249103483553428100427600619571776558659401311565320875673305819296708470149242046899367182638730382096048074165137298400073225459692745773520442155875813064341172121049108530842368630564352852691371281100698698470177034887776114557467487287521987937370676306763433718118530289613646214269803874442927103408102957811782763582948931708950387589838252209764853882783680548623577821324354917172803683966384751279404284896101045607564151163484869202952954436240349137075702540881336864434020922630590171922860741464101435974548284841303717502759344887840470068694967436368996769689741804424691728724154629455496144175170422874768616209412115868991553025859155566503175843763320187337063202184740912062490318740937321985387374960685824689584920213263473957169630320822287341546810072275142134236870409748611338923569024179706710791509653106276061405711565260281728292063067926720839282757216395665437873417901403842829930069352224139843334678695983137384477309068765788822402085068486746557310035025784498093672155780849422462291678714345668748049722023955530315175817146697909596224281994271808652988746972358818447422446892842611912784065362084831382858138126766679570540427875510145190480361201124033123935649658343518912922847529355796113283692955989751583289614984864129888263473115116106909237971852899179266847868675010619397582811016480125467209672231589224035957461748415947945754790741028559720832867777638113964824343509562159586854258018905938156695010670871361612526056536520904289888397973451359341161588412432680169119438032)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [7418055087223793486392288218481437709290328816595225659081503446701351071896357982265065297556655596270328503952581755567115550353830978972779911182,42090544034732784271695180545245267079366615177760806429695794054837132854037388333608350520429207042774349748254,311408347804187648786948344107287104401243004697383040727575501916283851579887912619527177116725596540948910919664398409293469753,233962301564954213651421278147269630010,36997412994931793837440328041502861,199140794345482287699605245233434311203093951682704,2744234417979515155211373306034811603392657,359054658098656165780101285,365738052561115274402231716270013142474425586928157553702642055477959032703581495662360981481502454188310939192891702,4640293040842916436765879892340651281971819457595281886464946384527881259908708806448866739595594951807621400699777161530,4536115777825355249546074102139,54455112777958980426108,573829897749107476168152875386218246838643875046397893382338574524865850371927594284102314395871873607615110921165181,23853123972658047252902510973786494,4912437462133696564074226686336,4437086614293694133112160033153,24016086405474351366305971874011524,3169281252668745956693143198086,2931508511770089520916028692871,344805736732530968753726919026649227914171311536216526272067944900218947693527975070014751893216948242650339418937737,344805736732530968753726919026649227914171311536216526272067944900218947693527975070014751893216948206617141669108106,344805736732530968753726919026649227914171311536216526272067944873279453209523693119240450405609589082426951822580107,344805736732530968753726919026649227914171311536216526272067944900218947693527973076172758215843138886935348267555212,3644649025913052998207131883917,5239046876671308893378708740494,5437327665273008792122359421327,5546266388730122256313482353040,5556114288125048972284382124435,5437269626206829298261298420116,5159816296010221388152397011349,22068687852418981315028874801879446,40891843652658051298917663467379095,20991059112561842588594583257451276510646046616084914334497387588380085791311571444457675442327438434699804329295232393910680,29856974740725743968868964479965593,2931508511032147689380639906202,29856964820279730161315023095765403,344805736732530968753726919026649227914171311536216526272067944891239481633766907541220389013287286291981601458985372,344805736732530968753726919026649227914171311536216526272067944900218947693527975070014751893216948242645941103991197,35374988619123491063346348387080606,180786691055417244786412842878306064799,14274088619335996136739944808491798195021060512,1377018814961397311337922372282001047773227418799970721,11280538132163766671033091220603794473461703446645128141218,1377018815095212671564847581162046185396555404418619811,2986071227274720587758410269547509128921636494270325903236722953330368492767988609916389551965454280888739958425561176484,370973870077892906436747544704749048947676652493366956633116284635994537805607825395040865973181640963204002344014399828933056933,14274088619335996136739946431877354068587583910,45615444409196696627545047985052165532476960279228844220621844947477520549344754523399232802345877172099303937568432919255463,110356576607101798487359603907814437536325272082856,904032306555553959089378864881746533872071292051986857,330041766593454182076881323,26773830569670458128924066040617388,43893452080509369971880380652951981,44866938387828230500183354170775982,44867176101329992963947234995575215,44542429766703452175378368107223472,44217911213045025448595212086647217,15745110173908939150254142969809128699843418546,110355506171332270396177284594863576318224663550387,2955837852688968134828366578364057828424634499134057545985305643079977072114303213277845412225788350543360287677639282488676792244660,365738052561115274401864581260580689925962336460550553219093832701630322011060640655559027745642315858018931551869410,365738052561115274401864581260580143461402645354415855405853877854296283907499886747227741347790585761135485912193507,665273642015318793410642973103405025082101788982347524896641472413257348126665772544201875170803065133540,1368924112056783303574543998879457764102498973371905977676823216990933758122880781139207652908622927852638049329914382716720662545441504297589247]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 7310505922200251724820697051109824828685144742477943609546107288988281065947435814142242816518815119437709425747427262487981225085860502016189538496973419080014464328766554820831671457660652376071610867303187912954567800863942613777414021291864919778132409179645826945420736454878620845995765404700781913664156799017202508808398798876312222228028405013719192708117435999972816498754999030303798932043598679441870412787010466582148102207738936752825144441361315467050586495876579792286318489129596313264452030129120565493018193847709406234815123270554801268644057124476662403319782254726857920298056257848249858278241016985827134134605242231595380390274374672923586276392222628960263482113451474342613305671785737024789888328334116350926914531818653935565644114273602755892720135693102126700184771057861148996627229814619734530027193378041557439182145377519936476043215747851357248237230876910666679689248054518175324479892183094270283478513874328394028936858938621120694361569069887747713689429990903418897581821793487880371072956282112248605137040092971878012346301356125969446814641931143676158786380227476292630301217569178360420375464030697416410509244387337367325529973923914254065871026713351747973581024955390554555653863005047905488600903295311414152403763787378213865995788374431044284267425603204129518640067825807636489417915767265313929836817550665704254495625057033502897460999957060237876294110017804899261882701162909359277518750565109646774723496805151080636970963963181251890479786914871712978944747064075507635648516765776232640264422846315100761534642938911183938519947234454612160556268902976261584745689115034846356502398816638770121681100980600474049310428253119856093708814340151533372922312290670693393885484607471864722115550599435734438589560542669411472364991287438494133077127154078256599794008558968573250451720596758627469725061525217285092964307223106308417429341732909342306656280030506166792341118715516717651365938939597140978334224924637840589856860805305741608631146036731291216563119556198068715030890519798513917750375003512926449278184733365917224818214034161725467828142609570580984205258972622080541651540032005250341083228865760169866220086958948658411829717914273781694248138170750589446372980374400911438737183727093438400368375063436976112650854563086352728978356101163310873312875945847107336905018727258706516050920282220049233890587219599218306909149705230629296964866641072777421537827150295199829742499833469719043414653122228415048364853404208692823353601753184627043570873296453842800661248831553146249134002617205819375913263358745405273886507885584775053127856807537842811758894947890882428330891082670299381115396997399186089143201458314928172273083027195431174739210343313020220206615422794887856593569557454701882807653986782028113879342920400896834915458575323343662791107177924501322561476254317659878805368271162687776730629890862832063802736915527081073464738220094332188401808105403387218494924571828602410247406008729937603428208428836036562563840575805632250188484554705783186330718233514150572693931449473)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2901984522646476960621228546986305709513282,2482865657495024521249879846918316976511563,1617136797513722120375236280231242420722287,233962301564937288689874613543615076993,25962752096817538832985289760184974,5449921675937105333832868654290332647977850577227320572973567584245453689293303334034132518289140959938714454,3169280043742926342063968492376,2373971973440353332822661843203198518172506,388070205934956382462778205,25962128096456084878763556424653662,28559851264042208053654481267596129,27098557094836009810795287969995620,23730502933619548032018248650152694586293918575,312081881204388813328113757029822070726074980764278002122301942029976345794625658439184837674643698837057239502465729486722800540,5279133646005376947520297606067,4660955911744164777845528962554915746110750333403846811640468691083130921636946115809149241232368998404955060,3495972896744041673226151107520,244591987919674398055284643804702350278,212686864563104971939007338585323510730,180786691213895330479694563797010488275,8458991859568465378853384250299432033233288286094661940204819162296241449673349841246633954418133954419858396,5124467356060831217446375739004618906636726749591177983415377489663336869549127804709387151928632770289298396466347351006,8458991859568465378853384250299432031797671121132175758326935784371245729859369813659932491014277888794008543,4660951425692828078671024366471399917613405046597762676193509008859061912834318300099028088095259791624084448,25078420473557216935924106241264957014146749374729312482211385065014121590382760578636452595491451635213841357372284877867357160566004705,4650379954730082143150858526316486885139848031433698722678382086324699285765086281942308724992378280852571177482132233193,567673334280936520832218437200588576521817847193696432857449715360776834743882517999708919772752519639096757674154989,44047504440974840368695135514623319506680130330683212885083736265925055685284162688024692179525381680157442768808201473334271]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 687670388401878341051321895678234638020697742940338994315386411476803817581680389812710020285731298942538618248313974754615547275740128293316749640455695875902092204468030826131917870763236915224629322476575209998591465079903563627602914242849554000548526724432691841876334650370644480048394328781672042251170996201813289791697537361582349860638214041659673108725096869105433404711962383015616763024986480393087905252828663573542057354552140787001961456093288883762416262970888114587444807442790454749095269800902708036960658889229857554847543914842186641745993955438983761820899771255636058354071243175436854167539872724789348544337000242070859857632993902313283897971676473204410620633984065065134965613290977366974587850627787520687831204941038262819375396369752877589260073968055003724188727022803821370691915597989289048882645591433790348357640642821775655983873894187950253946731629936287856729390220533523316777099055090016393613879287108165628911750750534653121721642040235975343399132198523656699476591502354852218987864442607794396819334591002776914158089675165921678486850448469070306597157558476900351986136773773450813839298183613292089258407912150895806441950780900357351692978500282486754408099347640579395349811468253677152400049082800004833871995837452919897952352082384876192457432028550255574301647468725008536450048440596220021616061359613484213679735755010036679140390099092013180523770382653868368046033768716287086030457999977140592623072625031781563596362860983924881538543970033781558886335498843206754337212575922978546420399525395355318113844042180049101825350701651311431713585095653299039105510902966108198636029379185187916700042423555349676454750030326274375242907595894674284617026008310239197056830706938343307620966643584682469204602852373821801451103230306969069075421550154677574680894024845315842203330798016444874110610694594012942841564785097630158725268014276877382435370265441829460236521766048174039798432768004595786779129901826663155441386081455912678216210811323045008269318560317591473218933182398419336177281335024525204284911408921288667803582879969938796749631159479968479566167015602090661566287672321035542038583877807302754829311871463374964960554780261142467754207626629944372725786072516405344361227939437984199178137327965084548659266250894531442517675203181403628397069303471912989569595087350985687770701141693075615618694719023263370674435915968587573241964119425807339411530831955667598030414587532067783579941227618537407122976331878809326254377579610283593323354443803063966349759975070034225643572764020533266257777502253411918005202424389471189530638340179789339956872210530467147283928784855342969636233040614361264367195176188841505002650541471751904050850484596612580879421300036170566471304153666466218724495719607511614397658519093060575349507382883629975059387523273659278305111954286442895472542326493329869956782489047037795688615468958108520)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [9991675835614252638611677436961386096025934864,568963797081644032676788425335395686119353906646785238854380525827815311654688418579457500880387042286686,212690516020814649356227553649929002081,82955770978,4660955911744164777845529326805333038434951130802954341050263686534413243913106350523976067276922474381548645,4660955911744164777845526534129868520912364179860053779161881553346150343552311796593707410034434961045560422,568963797548944186579151731408227281521307282209727432893717777908043585982173922620035887581998201543783,568964344695373356694775024908006202515641138408757737815053879654920439692645554617241779401380283391080,4660951429520617016252372634942760350838144125375000088832300357335504987578321258246408267109671397025225833,4660951429520617016252374334866974800970901201645413644824087880860582918879156469335667009394733631452322922,4660951425692828062374735098704908305549216327985062184729837666307348857961799650651270165066539558380870763,4660951425692828062374736555795511227465839539322737387781761859531571907745194705263977689988566142156905580,566442021587249914324365326574220112943462477357989839771944649515883487488972751889678032028862003177102703436340333,4640293040842916436765880292862664948858473739697073141516880410467596822505094406526801891654046111274884570479369231470,568963797081644032676788425335395244299747925382100283851337279750107832089165621984555680554422278134895,4640293040842916436765880292838220517142459906661851793255967872534979201781103171519168206261793535677724530005168462960,4640293040842916436765880292862667932797892198416926073810369291392637425241999190613106534437907470231866645679622429809,568963797415412404258473499481158129754695724996481576752128324806343307246095519657949639818264136752242,4660951425692828029780170184407491778685302024762421420707173540958657339129748782207061487430215504282885235,4660951426239740929073877619583331638941092230697746578823602246714693346007263102244906631220327948262415476,610769278558225063692659079303642336487719650748666174610991839471262794442894082985592286080903780661996225724259445,38013280590585171449986091358897327678994767335336468228414583725883292857330527369062437135992921411910051123377210266852470,566442021587249914324365326571235748566183583126823282650771606830519922557692622929514974333538415809715114543783031,566442021623999646874371279414282198129118571278865164846316159559749582974928145656152390326648819884983966851243128,4640293041143805107194849520990332196521586916611767760192323747086371947043800866267513737358969943834433083455242869881,37682752606192001229685666501981848947531945880328025268719238331267164509193862557428639704677333311518351380361180719717498,625545030918591371707829501930849775973834302712657865713844779722508831285168251646341555712168766053186341664038011,2562387610756998405079250584831723202946588769453329636388209687308754857027118595970713731921112648435115195748753448060,610769579226742023794915014056171058392827794311992618589128923603483882458791597154774194236567734222348040439700605,5003421929948979721770263177655451946468778296819401380367123089393484746254737169832272915412837114308228086433308580990,38182514099434170886246352442550958735819011550927036078011996119070141086378478857483303148841489582583286176895,2743953286622677802603783446541216354607201752388145195968805757430652616752128570700004359346017818083492613090221071488,552897581993989050660190021736262309035531406888951480842650936785461043863988495508278417583787336409467342752423041,311421651555557087659738877451111889300479335673522340852544073033446883956005216749638082678697937877944425874236153392307215490,311421651555557087659738877451111889300481822289704389785754755584874283032966437695839264848577782467823412779717532196549008515,311421651555557088110695749321543710199445383391399883499727867463670991629784884705252406266720174779903753860961506385423604868,4640293040843008176710519895743502228073812732970600305311648325303860998943620950235870721952658247163558607994568678533,370973870077892906436802595395141538646933967715926052879263479291377407118312557100004996226403284137479270778368549014277823622,5497680695676460304425072205392900127178508380578674253725113905437068285892589644720474073647882938105522689533292944519,4640293040842916436765880292862667435474655788630283824068307809544558043451295588696681736243925098180365949283611024520,308697109349924875426345507662783464864316153873944999104910283559469583729520808086542650662392892836637100997478587677580303497,4599945386497735098096794739984039087974332284578680415659112475442337007344371072785845929969156458816127031933157874826,2765985240045063563446242651354296838134923,180786691213895330036972706027981249685,1481004571746467187767210688394810408148119,5538028350021403112512570516193581197992182151944640284595240323009234099501808359892377396762863359053341647549979794589,957909102869360972214468936833057843474824200190172321,9809162813379557668365207738423880430771185112591521815714,24015403004543193477223899436588196,276497598063937933736694939458871336112,44045416305794837099736430918634799546370424317330979496021652863621370078836428870945067080845192578780416971033648369343665,116933333969616434252208668891460359412122296523954,23728934877907250036687133182407866278515842228,886073739766463936135585282934099888884527057478982841,7847263242607742227210763747446380634049648053007063194814,2341268975356205881830385299460412090522815,5538028350021403112512570783228627335679963200875185578180623455246225825169391455784028902628707945029150461131541814464,5003424393025470658926303357104567544109020445154997588435362736160349836840735609336650796442103547311021114947188923597,2836646320513669412425570823782266377968856,180786690877116401986188154424785018073,334986226591506929302600382357087984860,334986226591489999765774803113902611677,37682752606192001229685666501981820415102498032747329964510793372122225065243633795907914356661799142563355463822867372809462,1530005232583052626827539876662878144666880,334986226591504511303081021705903938819,610769278558242982470648637310121868378115205721446087764745921442627553977125325046664521693482026895471724439117179,2814904139241617774875387894919342241979785,1032591779732535722444466799437142705354999700507797464938055504265756247394658605283471930141399551417789,1032591779732478683942063507116629886882777859819740107519991650665195257024573922499357943158800618986973,196214311653608058833038974610208112332060039355873,567673334280887241798180239593086543595496223864319759271181439386847010618796440466171668885922634560727672936308223]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 194613871889456035973911213771960692442704150302781043511439838109557639293942134278642794898454935334731387223672300078107402536403217874581479706652784899068496324246024717725392582009178008767342092238884471157829519940264346442495605184484309120935242836415416849124375860780315822072030094809443025214174206663081807377357280355426449232615762482901509758230629530490486600989105105885342523645335068607928191725284384327864799071321651132734810619389897604618849680741642872935544227263524973291949020647834550060042584282700357907613552637141706385396874728140686867287498216943189867075150890943405861274775279575787093132698396748173740752727217598219288169804828152303898865635180611351087147829338840717408879723472554325180780704477223351706242019947545622674705922844810046418539497135603762774650448170623490487530289249664489100441176680918259273598722681911724472790702918882941318022882605644347862715965408046387462104101401086673790027447426457041813974362138688264730181270293512801521320319844315751645436884680972568894363079691295221984999950834811781456582434762434082617313010518701132190702824530585721109046695099077170590198237450476439601909715847761456714833666033878943440599724947230559008082415335717862377013571582439383503649923960506812025637915590297471800378951271345851510607284864100529498482769091909888704764890057933680055542762214945745223188447929548964019100262759671053259098494500584409136180016750249682710747786435727484986137672660143667501994453274080090454183616838418200811797043653959100066981869695622437893502250455520256997025403803823876137866019356947436312979497284556018238371967633912054254219030696890519710747440577236853655194712727246169094982186114062482019379198694588741766082060475444054444863684405670339686715349590002457603179666656406240144646426869390884307682712046455295825989917603034114707074644435295365520141423801442177520395502605383774331042724216144118914877883564902799942106148206100657706663805117165043841244416681509174742562299270852406003166312532980746848370622867726903037783824891117571850417906691418277777012595054928081025175647350829368210232897997688008440622429572491320646252343613359067725934955812320184745531001409841309977115773266919482799725154838706752535370597999515255906098259762497714417853105022069756902281247766942018568802449370584063252252992425554105815800042020429182515194502901855583633548230231941861992063474642405797174189822787840126305733882119808585398737747489534090841112966776751700473524565705911956991046708975819166866337230624817833430887472012395769196554616295207951162931871651144643569697522989079905301116595459436696176758684435044666062838561429548638239707049540544749951053080853347669193090251878548812235221443383904581840293523890405391306578636327009258243706519708400138667234347001789183252238359472615299339462480282851602627635172646095828691978946421269269708841307653670436058862322908872046878578096145217299148919795489822229748942030282479818710300853889224848611874548806291378757681512705683003563673370525376104421245804376955395412390836907174846175045514772501103367424177)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2814900152450046574232880324222248418614789,40242766921588976751985115715247623,25962742118342052648240021454495242,171958921685580037554098322941529692667444680407368495743886564713376448118849180737649364164117673777538770933360058394277420562,156867321842132405853503949265734344218,38182514079275647854125134655664495441225345049043920187931829851237023700349350597954614891340840507426075680283,312791155502564727900130147739320285629361105270886847355353243905064097197284848722745420347285946232888561246510620,312791155502564727900530669752987172283643207062141899289379183620626693582884926657897478798445413496058340838579741,312791155502564727900530645308555456269810171840793638376841251003005969591649919024212086545869816336017866637811230,312791155502564727900530669755971111702101926915074192778260108661229430487669012962540262659804370478133541091778079,38182550829008197860077974717749681097319265924368994559441873717332509655743117072312912678157548388689490583074,312791456391235156869758797420234835396820121756760574732715802395751232289344667369743183722277973044571316712218147,37848016598387609428690755355418699707593810027315320703104507390780052053120412140956993174450103335061361969150696670469668,37848016598387609428690755355418699710080426209364253913787058818179129014341358342139163054294693214048267450529500912262693,45367528243377889512057676893136403184908800241377925843723051270466896049399584059432105023565583392429324558703652723858989,1486468365370321746775119793369729260953134,3039019297603354737274027919546104333962566070334554485165917942574570250913983180824983044375752382715280640969778249605296072793655,38182514079275647620440430580017337381335802369216103296846120598520216655017360779403290292400221031624043765306,312791155502564727900130147741806901811410038481569398782752320866285043398467018602590010226272851714267365488303676,334986226631124637189058998297473850942,3044563282900834210339085026088920524727902404729529694033972246308744274904197193214038164158416512512602882859051251790183579885119,1643333277851200350167818181110087466559919368892456513,40288013329350044786242,344805736732530968753726919026649227914171311536216526272067944900221870830628896773153140462193723935400825322577475,344805736732530968753726919026649227914171311536216526272067944900221140079810231321531779342948152430499419346017860,5124467356060831217446375739004622387474422797923294836827482225291572811914156890100753714902637057775392171811336724041,44715231907040337174090,75909557226675162334086091795582588820464001392314258112660092965033696790196690075731210626296196033851844304460,334986226591490000060922708293792308814,5476950207682244258469408513615,344805736732530968753726919026649227914171311536216526272067944891239481633766907540571312281008105369879889144028754,42269215117471162128203851665415765,27098557114181036642074975015214686,40891843652658051316932061976862303,289791500822561956476607513468725763680,665273642015408424488667617201298138874064389011891764708755946687704558768301880341804234632154918788727,47371563053654512606840,689573290951031937614330630335890480928686758937543338272673303091710351978899192102243085974534321252708262931963514,14274088619337943634302814403349986787195395708,312791456391235156869992421002288684937082077255778509681915445963602656633253056338241008999306338601046215554604671,348932653486757012514218377358037032577,388068877769407265973051012,388071239078751689385287306,344805736732530968753726919026649227914171311536216526272067944900221140079810231321775168258191972475586785556143757,37848016598387609336950810715815839245647590397280776282018819064782911304119139319466816718113030896726417329808336085950109,2539937398570966963639411712870343561546603637595647109694241755743533894411158865837921486169425261272684455525005389889547391835806,877118411683607419385992169095189061104055598009443464970898611874,180786690877116401986188172019386982057,42918846508552015471422603893710506,344805736732530968753726919026649227914171311536216526272067944900221140079810231321531779342948152430499421761937068,238297292897622551462995815789189019706738794992610182309063426735036360234773615990786372752814366783347258172308491952965394101,3560993287111113723549601622057794329862221551591144050551398311761155627999545286894092797478407050409758790634143063741,5003421930249776658973827263079646961233807293979003875117422125037860021571756815014854609166344366402152671806408990400,3307929332865723853856846683841,5476950207681667727348360912581,446099678294150901181554374,212690516010896621932289288681827376839,610769579226742023794714765271553473072603261027039223078384920054512946261609062004040861137275799170783387744050889,186768216868048416360783676347496111818,2009142084206316353665429595411869469875915,1922010519275993548615007686744275989667532,1219686991570862150468904830243320515010253,14318020414761881342623731065165569923802570446,37682752606192001394817566853367093643390395154609855350448256489768556398538653639835434411429224164081184011409099510095567,2896598495838287357994034758253653700910800,7258416750035660559376935110049177773937193809634473909969,41979636580850329333320710053925838093116230185061113016192219837962938488042853482898061240268212036244556848256674976341714,373681555326057764698366512334178878756239993416345848019078610793336953136229934256728731818927304130569860539640454447095717587,23951942340528327494267452512553734806253903572,85508105368150104151647735891403807691071281012437,4549891071638355204385110300131858758770990806,110356576607101797107680383093341082296983585300184,2060145019191591904061881327322,234620424716309014562779574406723247835,3056647607797264389632429908775956073157200888929186333201660156186792429295956747860214511804611589283585989684242783964,4549891071638355204385111628441567045143863005,2955837852688968134828366578364057828424634499134057545990733618240193937423995040272037282592242339380438710233446064043893366824670,132938378182530959275584872833445011168,2782973838729114427978846281443,1687921514199112635445336672483242014187236,103857002795636974751005172469399553020830841229911707944820456,74707103424294958920358570356057338910891653525619513727640045797516613197897449013291359167799891532121595027177,27098557114181479363932744042618603,12721086361303743003702796297729290030987651801037982588510560053788250199341884041829262010656418021249755614656948305637053000021286640,24015393153007870083274670648598258,38182550829008197860102419149465694930354487205230040429497891851388963173201674073612304197403277226404665728759,334986226631124637632339300220736904959,233962301564954213651403263748223278850,14274088619337862504664399796668290998190251788,4912451969686253803995791793951,35339273541604490807566324430217932508003237424806448085807211201796611918,568963797081644033174840207046643893758034118576698500224363957192806602134326692370685114402975068036943,25962742118342347886217193354469201,204715715527662235232439632857025093458,2824648595312893696030530920666310475072891384104685783220780604549033833543818506572360190206018399632849989222193536851,233962301555014424677034017337763700564,25962742157029449979536206826839895,1408686130374462605713123404206778288761457063440198667710604699172941000873388778082423575602330930889903810863948607769954754862936,25962752021862809653139989676859225,290370052970161854091564477485846026588871671232438107,42090544034732784271695180545245267079366615177760806429695794054837132854037388333608350520429207042776765669216,28559851264042208053669874430386022,25963197756447100751516811624718279,4660953671999422600017443732794614920950003255778507748088486581282100798897087506777379078548892892943982536,14274088619337862504664399796668290998189957068,4912455596463658589289255051214,334986226591503298392764623382986366927,233962301564917945434038917297127464912,34014232647260450506971616765847073281657789413167633436292456676602257363,244591987919674398055284683396248674261,3307929335227231365466130161641,233962301564954213651421275933482196987,568964071288992016603691861913405141906255903599809930492584800323038737202030806961535496173283690258429,38182532481023097728443459203536446357079444160427615888091965789377212215871162193633529216744642836539296030719]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 684818164233035937541124702727952637297213140213144099653015811555462802581700747316242906195473542197182691001647500107011045113097382631076805157023864661173872657159236994910662746861352979670436255247254361608820078571397069695699747924170005640907875381224452365720764713709342966522068457118557362589204263266098681702555036237083565022798751001582885210665771374836523577861125336026419007709303824311444233705671527162732270809234074043311163562855247411667641638354096016441593557992802050893791259038302048157945543774895137033412390633040568771350340518721485504231444007558831805591413950854776554928739811843453389941488489687492381091084951190660458889401277546077113588551535614011203244522186519796503460095942075044805904788990245780818079067631232775023244427634473331779185839292167438566801615324250078630640175674580339965655322721349350707826020997926289738921200680990929578886079731702766014730165327399314301411208142410853607198449870057774873715047370555877394192409995686506419768079145745177365047869711185223627721281574084023957439046265322392456120733724549343309758510424940613107963135790888214049788209381024181556945439490765275793995458219472660200968741188030917215709522829902916096800971685925251064105104754335968932249647008467526214504877404149955930137321437068758218823157674217159292570356730264301697538086934044094157579641912868293826393146296333099213323157134903611006205925040794203599538281223540543813437252633971883255764582776389221160407699268841268277964126526879194195472769595518975812812622446218424230375908223934630789795550581187556732970253393122323047281723998799926426648461860687030155055561898736030615037673408106451745934020467832537145958761523649952274455586189415963837820574789345975947184887793936945661321054064276891153195147439723332714921031780024268229819150489639941700067613921088133212662429573757746806539108417414800272652088001077232350470933565177728133901123466459850844884596951237802374869379356383824297108673301187859024417213998118528918424889538915617274579623590458091248478042115982834426609995178361263417991746292479633275701809917919960440890010733570468666134213463742861859590918727932961606470551941163406744279747015347551692647900213448704105433888557713051775133072188763032649840953487034187978066072608469244493991695993638886141680134328837205535193745232582898714642705625576063069596008024363418108938423848791973242334049809211037907728482724458991949507337538505887207328061444974199814405876597478263721960397772295755368766733393223183835379274009685729191535998576268086271180849297929237381274551729421610640503180421292103827397780971261811431450135835093224936749242955769708203724127366300308108033225322591428679366944719808572050664597598579782310654340664036617271041087438700861435917100376004087038227619829583791717065365349911815723258283361091963937200699399791466104776096119768886885655864884626520105620669494499079751972243467865821040146903528575615799870466263471482140417515035770535693331136345255992591222679388314080797847970644276744216574170872998490279971447949508569584351350040153694489940959219908130110370735093525672564653974674901580620057729065547103282921958366031670204094743952682882501929386261339493086225457219704216619551626546805853147163624109218591396482624513342638007926123437658493978424879928561960012938464425588790769609348953387003497381917543309277939875056752)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [69453621983519533276817854237476213588565636512316878856546976883442711813680304205181071421121601553,5516518345920857878089835913240,204715715834672573900997509266607874075,102050766867106107148710146799778123056234725450622634407501853,610769278558225062052054149495548993920805652659897078578452434491484363085325682500497956306621066249073227431256094,4716002118273135931316213534113058548588841556851469799003766319954679089188615347603000772760702393417572384,36030112684215628106932715520709502195288854289382348421151709764219872940952028856517988514618404732691387115699315849404449,4660951425692828078671022909380796995696781835260087473141584815634838863050923245486320563173233207848050723,3367464108536527704703445377062,334986226631124635565997719190605930535,312791155337426094369326288016237524775673197722566070474858148056735767492842156292218685664916063659296673505583144,312791155337426094369326288016237524775673197722566062246933185571944111498053742855963044920460267784179585657184297,38182514079275646285318150392607119723592919643867927520377586129387708917661068893775392792817956833108053565483,312791155337426094369326288016237524775673197722566085285202682063454842397066730367398035580439831235939432824676397,312791155337426094369326288016237524775673197722566070474858148056735767492836711774347950649500649665577765214199857,312791155337426094369326288016237524775673197722566062246933185571944111453479476377808017758764702502943958298107954,38182514079275646285318150392607119723592919643867928524762957526457002867777918674338543612781276791912922193971,312791155337426094369326288016237524775673197722566062246933185571944111364249271664779306066409516964039154521448500,38182514079275646285318150392607119723592919643867927520377586129387708917661068731476491001277052846336439853109,312791155337426094369326288016237524775673197722566062246933185571944111498053742855963044915623826599929322752024630,312791155337426094369326288016237524775673197722566062246933185571944111453452252458901778825511761488548201890947127,38182514079275646285318150392607119723592919643867928524762957526457002867776589446342758696908372984855326203960,344805736732530968753726919026649227914171311536216526273072330244679811015978625862112235294913290976915832071888953,312791155337426094369326288016237524775673197722566062246933185571944111498048298338092290093167784040126016611524666,24957425206976408805002119425007061767331157245362353097740808219982589924927802072700717596113301144366192899666151292903483,204451227295550740930577362329657849997976840154008396576692700938097376665008554579876537982129980917251647361199209262958616636,312791155337426094369326288016237524775673197722566070474858148056735767492842156292218685660079622475046410600423486,3228125138763973163164268291291781080436915327641950705252702219655921122293862299573286895257300812860278919493794766911,394058244478024067769075719151828745170520985624298334608007696999983674717839890678956980017041302203893496911339584,312791155337426094369326288016237524775673197722566068829353590735529725337872973734868180682180198025716810156974145,394058244478024067769075719151828745170520985624298334608007696999983674717839890678956980017041302203893494495420482,312791155337426094369326288016237524775673197722566070474858148056735767492825822738606480613833380493889686531579971,25962603507745049890820435007545415,568963797081644042624953122212455579254504514855701693230315410549576024042235759501152095522036511776868,76360477402574573772883830537881443327156415906473421330088642041936467657679273704903271348621480298614945325157,360820050377071305521040842085456277883866516007575384031961546941285716955353458479838867907802705954472706457126777965001154669,568963797548944186579151731408227281521307282209727432893717777908043585982173922620035887581998201544828,38182514092714936659570330382452361965494903292628003175868200544952450831827032975516547411944760050327958429821,212690516020761455292034974252266397822,312791456391266514116735451614970780993708922185967065640594574428658482150619291997421018234460821766196819038150783,4716002118273402929695703647873357926302112750865795137069060901550922469389593125068723352829455263678439552,212685647935447449738618691502568415367,11539956782058857182246172174013888912818085969236243427652082118679807383068027245959340138241577388102009295260135028820793688529674382,334985658634503496242735624575231205519,568963797081644032676788425335395575556606042041155860587868793875571291759857397785661604150754574180689,4912455596463784758249345556820,4660951425692828078671022909380796995696781835260087473141584815634838863050923245486320563173233207848051029,69453588551685089675232206399745575413851257335617602011201231443105657009574412489299049539203866966,38182514079275647854125134156944876831398840142156887547592334024418133371554445080652277893217327340599925383511,3722383904491545510403096570307982572007828163642970520103314521324239805534210595051118305632045034974607242325554995545,2490029344076640949358242302562836731094837034732211692625862289556853854499947407742009989770266351832684504700386918019479923433824,4660951431708468499618913507585156304105718293045594600575213678631204442732558341229847841992970751040397665,568963797081644056551460743355650856408397059396802855223069438004601217016165971816922190086874933076328,670519418897289239574988980171868136772216545452597609,4660951425692827915688250780347560554959716696401148809977726065927904390410216375261466620880756305408663914,334955235183432348950657159001613324559244013798133214888611488183027040313702906721087435652100399227850255425970539,40888090232352581659015766479689126533110841528092433458082457053592168007043811855601493609875537015116023308652,312791155337426094369326288016238314014556153257313984930749256287818674596412488217849452874682418737238889554092397,334955235183432348950657159001613324559244013798133214888611831468020716361273213681186176056702469402867446816285038,29857420399139886651762124353085807,2743953286622677802603783446541216354789326961034307296367505311195357514249854211861142439463375231496514878833093091696,33055360824656954142239234090262096157177670640049326275655653440543812483311529418150695555840370273053203819643467781480817,2743953286622677802603783446541216354789326961034307296367505311195354519998196193541777460437203187307682340464077414770,2743953286622677802603783446541216354789326961034307296367505311195357514249854211861142439463375231496514883232213344627,334955235183432348950657159001613324559244013798133214888611488183027040313702906721249734553891940131843623841014132,334955235183432348950657159001613324559244013798133214888611488183026674804467308781955256401025779826754401268244853,334955235183432348950657159001613324559244013798133214888611831468020716361273213681186176056702469276753463915684214,5416985386986079272364793526934959115325936474047640192797210325056572904513657297554263493682691106397906093554356298103,4620119213670234027486697579821026320160339651843477312550079193954590394816778043678438006038561470156145996446637859192,334955235183432348950657159001613324559244013798133214888611488183026674804467308781955256401025779826754400731373945,3307929335227231365467203903866,30994037522090575153813840025559419,2743953286622677802603783446541216354789326961034307296367505311195357514249854211861142439463375231496514878832824656252,28559851264042208053661078337364349,334955235183432348950657159001613324559244013798133214888611488183026674804467308781955256401025779700644815877284222,2743953286622677802603783446541216354789326961034307296367506315580725917432999417368857461694846149479364451242963214719,200727545010089185018760643022959124865,42090544034732784271695180545245267079366615177760806429695794054106382035371936955636146518677747228734583316866,171958756149226392298965259302585240327326301689477376429517094310523089968851841322197806320756720329311787883381454370525782403,1674876638836906489489332941746489447999262448240731486252230589815531230529877147407676390998779627921567038894007447787096326119813,18173175324425448611855842653509850739868314137357551343774536182487407332018309141313781149010640373222789182626714450279163811690815878,360820050377071305521040842085456277883866516007575384032071974882836174001952519564457676097685832443901209450055712024475836808,107074924672382841248675162690233555042120000688759858325168521,2332246036804215900374415359562191453559487294068923375087175944216970,5568289091081287919682754365303402333796002135489333342366514080776231581751460754708490465818686545621150876841556418955,37104328633500533613856068257092584935818612850927805531613928646551818996041789252777153741120827331333288552850602072318350,337644682622688423273093164504631353743,40891873363220765341768491141439889,40891873363220617461566728757322132,4529458891801735074450658723750162647058088902808206800677415492663482767326523181739482893627141727406406378907773280663,625545331550389955686403243880733266325424424173082726830947166306767100276035638794692975938799172118442116919697816,625545331550389955686403243861337174349285936076746341337208452191478686408517903303213160225284153276799330805719449,552897581993989044645150387895874883384378685452037994178101207622608679147379200750558614517348177903905149143851420,44542677381315352227436342755336606,5215487221687159345293955141984121488895380865640288417093359814938948753030935681236042746512351823265489330811651072426,4529336991393704444676040206064560119138209471116231623549922336698749104662574903982155978945732831962978656011669316089,2490029344076893154219695400237703573124122214271130379410211334148822565054278360424309477231739267597814244976204499339814983803391]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 45832715990585611588632174371786955856535228349798783070680303144517191090546899681738821365958157140400567262787758163631361171881749846293400256984832581673276793361867949136916636132112890200036049682490195647177158941752355278900016180251838254337888199787491486025923143059619873479817644741234107447532609889114801618369641042081148378609418314810076847163864025349559715427807691154553401412767125040044123837821740875348744468186499631075055739299300251665474779023936485256362272841565675483666061128414675780831757045306065248956585331301857505770159728678860959302577505039582376917896534289081820281587683616684507862754969119635153204099799204441078980078257808786001196718897195566587734992293675324301208288804789142533559316767561590489564095163782662031076585825020650078071722509972883405098829432107553338496736120388323899336826215841793385272480744212112576578417386606011620997919558414721280190024279992617898222325251545465659194785434608194484531819148034952246928964784352061786066710574068060262173183752293301241385180770191380297658646182014021505519191621677876138605395193549473722918279763772485351173374960165251911258674510145631413516508591362187018755624031298033428536067606108340328968203683133255796445679907540561227291828710734603302422256849171389251396342125338338222982514089118921172914721869033707140871578542452343620733852142932912264907661602652192263507863419123401594374703011656341690534044359254994025422111853644873539648781870861581001714761252397269291180858556860911165251837365170697437120415764485449063137219205664908600479827849786304860206081375078338551727373205613339403518037161392050066056166146446548851500156827201771773779087347894658593686196175638365518170618740526697205662852797953569927224342724217912033744526700622346339584934282077606539874331838380348486306531212865262335124485292160665383958107806247455325959365748314503953839561966758913424621234575404230929634553251375656701289217831495818131128746755972105763214434162706277586393527032424456200603821651281087453500852484148810696903512487071065453454657396979689427558569595363865383466879179318519838334818216854474598517164007879683905988677773955554960591418024408524121488258715561347968345492626739775482517011830051404019861768930277851915357933491569983147685112154462190949118523941674088372307563298061582737259090523828405158301155218524278098452464105851022866576774122980879258376578666275682107644456438328340324717372249885499278482598778621023222727026400475843289016458401973807400816384975966674919883587345946346684102777582455230886803065964259787806922561772982924900155702867811353668936325653088389177791598390187203271339766004943978757450037707054390711594029325273353103289118126076556557210269080074460714765857711240376708854045558076147347296915566513782372948080515312209953496994189102594183614863575983764398411286470974193704504969353178671816752435695188671364489799406962321557241880832456659553429271889040519679290701123644497768000973938221102481728109787207153327708614278393837944215248801216821995445524285464245730348970251510394431763818268990903146657727708645258355553570770089214730958065368104706798220499509696857430581544065080894859172423649191748285784824295701028349276197668651917)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2834735508899170682708874354931947240996230680313459685490458179198739657211383785114493450328417488835682383385055044275,1005714842826345033416588456741202256034664518789774425162054704821798020525310127311094972230474458571582,2562385144524194565073520951429017802962314835743261181926876656205366164680434945470580829946701387299762082710575752021,8238815992433418513738745444350431685481200882172020770460099877203115890460799858234822500412742615708050431]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 13722858566959601069970952024850679377421623983377158531476916215572586183893308932516707369351426981494595044821032193151426221307427011325972450901343191263623480085467043940913737048209514062652750197835456451986451929296482943307483478718034526435155196151952178161007028013850444780105237720301386241032801987199949986976866835518929756235773832479566229842595670990950685001353717953167195333787212476745650949538666392318245857599169323805707880566232142260650170514333965564487866565710401033799219324932397811663608689683778530042129614136036336374084674152009017317295770604138601345003198362970429796391682976142388217802252723582491129269032060015123487207209746083448589429613591679216373753352796608834850389979633908864744740561724261762019261587189458309243596436456128467774523195948104300950484285805176464088896894799857283839180030664491062184979735829236883068926896290083047885697864837392678563547845709549751623310092245667017672502545574947489956660421984599751455396868891371489073045391940585632668921376558628197249830287061484306475205767004943452747360582273424467960089070076344262517255056829341301825193378553815649599804922546937604918587397422670976515859012857104488194128708751549315245725957365210109006413052800978988044124499364442704345468442240868488999280444469583312120808246438614009604475028411727458454414536583507282124988738032636622186540218980003615277196780312491354127534966600526133760741065994938287369243826392132569750790402417736706542188680492763655216473107916791187738368831097335367400687064241224934570696478623627342171533799080330798308789493444552052763762997322424693766191653063663784679440153487348024863790716488188356034126855869494576045726104855378660935191633913750845079343698078563964429434111434926254010528134404838736816478286718441554914357534008535901452342016739836978329254695673710833479773642913683760251223379742881997386278726743688778299239747556342060729394521484881207529223826606528817314325450687458676352111022503793666939539438131777203755607427070840991173384814097135883395712244545259794243583854502908591042484070653723276056117250288716502236667567615712201909257640532844780337815884882513509945552920283683652007834625934341802326715705708066446943803985235934427433950419230584896746038669465199112061768650707602858381306295210663452402128022394190002138478122844401206884461115857766488258719396138695701438539139065833391031053353784266982836486632404965660483411944215967785720777512604238426267290815460255884199357355117180425331905828812805303381950301016646827020357127092384589372750390431868926227345069102748468801813878666793938823978518212900799036927147110908210660036950698877188315880351523996623316851970362404338902656005013387737357762261283536342910949)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4660951431708468499618915450254048529834789212507501424094120321038043494872079593042257580897255956248896513,625545331550389955686403243877252428629376092056229314726211538070824735246950247428130001934511686024666771930326018,4716002118273402986734204836908687045420095626301546344314418102481154862114008311615351159257446929485898800,2482854356379693144054891637277371528389681,5084117238639342385668598431430485651585133285577106729780044575770949768702699626359165210652653417472707977907141715050,5568289090780546026442146352827115708896851358513772696712551175374757305956619930360166598616999408780652687940409992304,43893620448823244052956347889722494,2582562669242246015755757593106571584841654056783048213614449454651531671898120578715095646558952258073893558153931498623,315254232085235109345185224542781561429698383684232098888558619943636051765311664223779052971441729474883836893570176,2582562669242246015755757492965882490915081646039616016027170910540505338824543700094713715833590668548764069644740961409,312791155741119941210241056088772134409941732296474175917606822507729479859973533762979941598350993566521445696251010,2582562669242649678239881768908953703607212811517988314057497135970668709604342421331979967461006614188052544530860319875,5003421929949126512400920768765611151941059340595440282567103378835233259833480817221740275228874683754738702025698157769,45615424231674984582240550548992656525053293353373341625835989392441933117202189186780941553003167842681293568776874095650031,5124467356060794516985476131077036402756131948788191064440171899284977182069689102436244903345973545822707571558361179405,610769278558225062052054149499030256575674159154984754315480180372187556140907116522581204144873182728160961059988756,5084117238639342385668598431426411579632464313404569838403225819448846831915367753857892929753944654873181304494774920469,243712663393941185719511141436834822636184969611087037474130947978003907374983186770798429105273491893017797873165393026667881750,4912447133983029388669789578519,40242836255903469112285819234067736,38182514079275646285318150392607119723592919643867927520377586129387708972110236015299459303696840913481468323100,4536115777825301100790985237789,160038985917714333818021995369783525306719294602265537405506537787666928946811676916104376982364152349748098642892674836785508907371836056862,568963797081644040635174509350252578365245656791712453101830205650422119400066898826079381400601707521311,53062934981452133112394833893445049683026379861633163667829053450015094975411330949963088117517483220525656417571,4660951425692827915688250780347548794383901323714346621139842056810023067884306816787014687593658414646011208,20991059107636742175827972851580388615914537676178267978962238784008742173449472819179434240792014230292999401086120693441865,312791155337426094369326288016237524783086605421314214377019594740197703516910612566018646915613367179986521653617994,38182514079275646285318150392607119724497876638344020309694774748559289980091627672759596311661531457585860945227,568963797081644056549032318308425658022243515603770376635931701024023132381846756375090992152837573682508,69453588510942877875291240904180028167753330710893103606554045785333726434960417993837483252095493453,69453588510942875932622348678450957248291423887374196964147206733194205183148008254933198046886995278,568963797415436848690189513314193351102956637534414194372852316041350940931487772233546799858738337523023,568963797415412404258473499481158129754695724996481576752128324806343307246095519657949639818264136754512,625545030881879713451542388336072077835403211927432284752529954183453866561081566697957786295306996316545986035033425,41649108596454904383660103832798128072611914129860410831986159212290299484368383314529852497012549673253080061243729735951698,4660951425692827915688250780347548794383901323714346621139842056810023067884306896015177201857996008189961555,312791155337426094369326288016237524783086605421314214377019594740197703516910611901404649023155430728082991513445716,79967838809709166571096723610263694656881623326554189304536551613521530192510592714978333926638608925394083095894,2562385144524194565073520951429017802962314835743261222371737188463339580121722709115081884384895087603249359022943479127,312791155337426107493665079987988373015211872436634296748230375249927236089332461944089659296358960918792514167743832,5124467356060794516985476131077055798848108087276287400825665637999092470483556620171736383161687060841549214344475157849,69453588510942875932622348678450957248291423887374196964147206733194205183148008254933198046886995290,568963797081644032676788425335394139939441079554973952775859626075442269028836141032314748634247389619547,5124467356060794505786752420188034249162619094821802089098822297122649456355486814047715107070739405408050047841703404892,656327848222774820025808079818409674560583000143333963990534139600597190965363622160132508774989316507290573417325917,38182514079275646285318150392607119723592919643867930332568257317821062852491919590610855430285177186748947604830,4660951425692827915688250780347548794494369706829104041710787933173741452647903679502430056117278882773706079,5003421929948979708330427592667537358199239906589877056440891634264298802146953684920121282425594687404566970572380153184,5084117238639342417025024821858633520099290630947273252830800192224499205492568952333167193694275213812092782524139414881,41649108596454904383691460259188613271910321633908655299594969326306831542730921928835089254781745905040851255116325747533154,610769278558242982470648637310120654121123812020956741359809071330566691053757156780709623557325719336480791314146659,69453588543536945769894262054671792660213744691411728436537486440561095212156887290245702714470278500,45615444409196395885640610020360503214181726649862918387098936102816840135652232503176694525343399179845511066608909376660837,38182514079275646285318150392607119724497876638344020309939980027985429899050294499257432099011223421761324426598,45284896247279860025886027849642706495482067353068703292103715775146078788811982970782029741884312652454349191057829064189287,4660951425692827915688250780347548794383901323714346621139842056810023067884225667336722420811770012874417512,38182514079275646285318150392607119723592919643867927520377586129387708972106247682255185361564575733375819687273,41649108596454904383684741024962022807848877377169839773741777497784225555132138366980375882102129050488885495086357237835114,568963797081644032676788425335394139939441079554973952775859626075442269028816333991686182549849003631979,4660951425692827915688250780347548794494369706829104041710787933173741452647903699309470684683363281159693676,5124467356060794516983015373842461843496501356307606599684567560759048927541523145692932644699901766538454600010690569581,20991059103942201877082283634106513841867283134408795933655787779933303706699846807194787310771909084759301881756743037461870,2562385144524194565073520951429017802962314835743261222370091281730139612634258643456394935396961558198156978982463055215,171958756179494517777058067530600561392576783437076853574410171750704660656914962637130349301756815074661127104880816657407255920,1408686130622419089629659689210679798961376030066161328680318715561758435224520670391508336915179409877831301620240626859176336926065,38182514079275646285318150392607119723592919643867928524762957526457002867784564814317468192145795827217008272754,4660951425692828103115454625394630030918062696305957529159718872088356321607924544877839808902070923023197555,38182514079275646285318150392607119723592919643867927520377586129387708972107577315899162350470888003987694527860,38182514079275646285318150392607119724497876638344020309939980027985429899050294499366375659499870994166827820405,171958756179494517777058067530600561392576783437076853574410212200498291426690111552357327145713716852478236640892880926395180406,38182514079275646285318150392607119723592919643867927520377586129387708972110900629307255281947575859210801489271,38182514079275646285318150392607119724497876638344020309939980027985429899050294499257432099011223421761324426616,38182514079275646285318150392607119723592919643867928524762957526457002867784564814317468192145795827214592353657,568963797081644032676788425335394139939441079554973952775859626075442269028816333991686182549849003631994,41649108596454904383660103832798123998042638224478451652939400145387156541331139831860003507291186987597321037557783993623931,41981250489486909345178001216548710467531884651266158455920077918370411337984280510494268178509289216689144888918522688808316,568963797081644032676788425335394139939441079554973952775859626075442269028816333991686182549849003631998,38182514079275646285318150392607119723592919643867930332568257317821062852491919915109597211051803777292201731455,1408686130622419089629659689210679798927989009916533621539560805502906174690921264740486461993553252940465142290652030315530155042176,312791155337426094369326288016237524783086605421314214377019594740197703516910609906832458884652186925937480171627905,38182514110632894597155746839040933458243770330712846226720799080243650737790104260661513047700492491203408930178,38182514079275646285318150392607119723592919643867930332568257317821062852491919347202128308805031906769165723011,312791155337426094369326288016237524783086605421314214377019594740197703516910609906913588523066793571604472157808004,5124467356060794505786752420188034746789397519018714411812236366884664385974513679997329347730311987589250854938392765829,5538028350021806786194599886222322211498732207236679192736767617593457336859134705300963692129038085874721788611166053766,5568289090780637735029538311508914198248091721245796692140457745681069304645814037909434525728369236751220771136322250119,349989309384411872475812661678647357167318431187257632377361243661343585783234162899076080205340172658442875269973917277215630728,36030112684216379640559203147342426829079826877231108639567360426578499274062919163406025189320313116370870241684286068598153,285799435537612702230394084892914165130,312791155594304672539232337347378029490442138323792669649853491382821765170219708906313453665857727641442784945218956,4660951425692828103115454625394630030918130096172625405759205539626073870684608637738896160333273682048820621,312791155337426094369326288016238314014556153257313984932557061587612961793498111293183369437583703898940668582667748,4045165139252812746599679737397761170300674789183646162020317244597541320919271476624783929930698020139394260868607878640,60277657795739363828296667411068063363687741811549246855485113468883900253694435084063860607682584220252254610930,6920388160164736850060782661263978319641599618665360347661786839957528765496523806260551154614255512366979499848684752662994669159374652969743571006819307464191]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 794559185008869116846125487026558661616634324344139548081039479462869835021736189436892425658583816461566545576263745371506700997251021534644533806049091350688591731325495326760739538596444650787352067609643397949391175267504586374813000117696352313936227531162038783060867301678856958759642477769980100603263192180330020701557482108595665877928677363680670832044393479293661795967444508558488524852977556652053329808792262977606047206502630675332752871938030670414025575329186700419643107375103338235866486076889967120125535023991478639272829408892433652964027148998041805616931769444668600945015950881092134936057397927175373299031512758264846172097119717566856012165517813820619824466451044194207690226718575827084726250841832953357765429274686227687432306988006859645458382257065276114395357262421335218626066028622372528056884466222974680544539693648220799990380488299461322611350061196438031706291040042980228062715099826674035377943499276210703064182577043936062330936373817586579921013990313962580679636070239848165422659874906248219189886099787292814933180090847657264601664988243394962836017784524866260334075517913765797793724015578636407678220004668324802428343561767570805604100315662577273808729078118640853656340640003534311830766481819622728873323869366224619419031698490523873057039512372901228333807114545211139234769544400208413468417618101101860742837622073820145420722801106200906255678127707944391971887768016107205603447308673500451782140473951236864457447170708470880047976376037752104506888899704041877501357372416371463212532281696392935372555528352729248466266160368420251653836302245858370080268811226507906697415209337093944186285634965982516211026931192376534717931408671287147409497963846512108215043617420374035285685547694065729537628327127550128370888277329089697155842536051097786240796168155482435756454476472052115518560180357611592271033987145867581221660801977913787174974845216949708627447567175563201632791955543520133747356321844035109636857051054908752100172351547632602657815199439453909118369633140829447204119541139581747860495475942934043439174427795557199784021366133016712216138913959534078164096506166371916118854961203290008307457474802263056148453885089429734833637749881062777364598775495993302305740487183741940250842037977876494678158312585061106805190226003340543617194458968328676092376192386210954292502559253535488530536766023532759199100429482973003720797202285965276941791036598187992038023348982776171802555884479920550050941743720905173746404000234511397171329454894207367128830042226475496927555118947386230596981696523385382580336468923980916376896463482986806371859166371822186562249489192290575849386434869358823188096549550757830523096653680652039042767437260353987330715121450902041016110503054860738999381543017897797642020002146618739873403361959393663351285886861858222255182080236136564886872063466155267369183422301899582627743112485238276352070583906892913499498823693956171820364764121885512960546410813062585474353801784855224606173642175154593212411094439151769729268562769596851659866593514513463314132530328495397448434698274053083662704636912417780236859858582388293278269308992394802881242264081669011944163675736920381)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2582562669242649678239881768904879631715252242227505456146911564236800738649585762551087046601416989392866630031156291087,1219686991570862150468904776200124986566334,55467842586212538337753662024557330799059078791715283215433319404864121634955301072643948869508281331547694540481,20991059103942201895457151139471473122348756670358075353630297077934757450082318823866610498153216602731814123918237295027911,5568289090780637766386785955687578649762954212631478093165373466157186508141743015232057816617391530044286055367745578941,233962301555014425119827921705714591688,1121972920595768334310798465099368662906378503845478577271618849172697903916924987133249487259373881996984850929515475633361476017570952287201227,312791155337426094369326288016238314014556153257313984929744870919415856960442567144251603228785595867758612048881612,2562385144524194643468688623544165757436491835265311423213676823522921495962126891235033854606030673643218392299866269645,312791155337426094369326288016238314014556153257313984929744870919415856960442567144251603228785595867763011169134542,38182514079275646285318150392607216066229999176918211050994246938405255976616524228471387370157184987285923407823,38182514079275646285318150392607216066229999176918211050994246938039746741018584933993234503996753788477959677904,312791155337426094369326288016238314014556153257313984930749256287819040105648074859273834699703578717331021919004625,4660951425692827915688250780347560554959716696401148809935821159473297848708071785421445993483432736099248082,204451227295550740930577362329657849997983305598937568317347535290790361186050576075599524424030804293265475353099119963041540051,38182514079275646285318150392607216066229999176918211050994246938039746741018584933993234503996879898063350638548,312791155337426094369326288016238131889347507095213586230191106214518359234801406006171485871372182845492869176862677,38182514079275646285318150392607216066229999176918211051337531932081303546923484164912890180686329897125998077910,38182514079275646285318150392607216066229999176918211050994246938039746741018584933993234503996879898062813767639,38182514079275646285318150392607216066229999176918211051337531932081303546923484164912890180686456011108898678744,2207217035276348122747456309737381027280120174599836737281202971425129183361058159004881166551234203726142470060001940798770975451097,19535199401575057602645807300237031923525710896881975296683330180846974431202737716391865442054062576048315785124852022156390194087045082,312791155337426094369459811651907542284991293694031719460367026338114718439870985493166589457736461311409792070297563,42090544034732784271695180545245267079366615177760806429695794054106382035371936712247231274857702141370789111773,312791155594304672538664896520298632907751653730048287627306521139441775171711867434279962141351796630725392230098912,4196468843046563884294808370982497587585577015482963372166944559897021922266455419557565708365889707014083532588146862054,1408686130622419089629659689210679798961376030066161328680318715602213166574239493160384944381328358565682970972150400395757408593906,9119519460973505642021354046259160527131105733175577238038499077766896486862529643186732803184370467221907443,41070664446240822753765176621500075489319416047623320169841180025699898377474038272968601084786323655415760030719238771681274,373681555305881471593365322531755368988300726436652703341382764972320873441697223189906626428004854455427315287350225420781987839]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1367103749105414482356949835846755649251811125115625381638521715468873856439994148522496542303291697967081826787305424623534993011718153725538183314231792086229146058711416004374589555216776970826309724916218153596811066997565455731663469934505239731826985923478495928967784549227504505245088493397055313117223832241011026445391485829229285876272989929378762487089751293826594076019640578427258596864648239052606990881880614651265301365615792051442337004111760333761364301911910274069879513052834076678681226782307031096271971074948890010303601530779816785492592918986429911415702931305525158436680943704093511112330496382475927794314522527199318035812683923594281697156234342175717176613431878177804794783830124527995999098268984261725272059088104233816776552724229817884136144550552382930242328779455721308739000348489985689948691770259931299135993799420400067791171127313534071437436002752642976403248352794889955238404276789332809982381409848468579015611510434090959438328051821498814415484860824899044563285855653497123412395553221866558549605934177767211569011055467012152682891761521262075932541738208516386619853303983541562713817383215434936618513446648169090262469407327387692623683456389103102025916953056426634196722965004139674776467724896929121392858566507885857978066235789642883358654291329095848779277362622023140546037426994653786316836540282159541473539739140198380836870589980788328938602429100649864936614461481405888934952822868409665597456011016874832467572337565097653375821965026703422070101287821242108538485806771890119074111746739892052560621174212956113308477330665744300800038081874206589417544211138200347256485603635087484060076441346569707458523523318372349274142630406862747319303249806101137994425235039580911653074289269299074890085627177437816903158211110885343589541093277993258855260057619473446190228321100616898776270432778273067561153867491321341903641017064181435278043564494062894578618973835039750164167981278474519533001369722265299985692715972191859796906084496713820356776331980892753376381606707334394309346669174243390759464266098730698371631525643502538025888598389242373794958716261738200339523286606020756350410715055838547378208830671239554584518874491933779114077278546980508092162434684446166236898433064676296991711741856404567818208294484097364783778522920236619753454149143264823093793353167249038608103962320029447899391006956568276712559018499417803220527031889795726365934136164914461125650753890581081093113947688258741073542015708210041040195687952379266556927641556005584655942435904559630353932775660891592679846836823217663105097768102417940476448078723694127142492269910055799099050004733698324922058676755684512092327304547525311699297432183268411258989228766397763738423142182263168619232223571193282347304461106230395244072395284563900870691280269087506829026410741024116548541584000458064769017400474464173387158244815421448623041675562334735644953444980099261)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [53062934981452133112394833893445049671265804046260476865640257473104862600707387603498548239131386609300051962010,20991059121181031443961797829367997406104674883311509697972858375274664926369847603213212571534677791367175637639271159015733,135891429498398393008072684230602280359671739310214530258378819898195278608727778518112472390762080738,312791155337426094369326288016238314014556153257313984930749256287819040105648074859273834699703578717346417766148580,38182514079275646285318150392607216066229999176918211050994246938405255976616524066172485578616407103504241502695,38182514079275646285318150392607216066229999176918211050994246938039746741017920319995342046060301891544889272809,1885587350758424384954979782527842185297307522981425416771593947396576140070757990703481335381730921677907165566023088697443616926187,9266303372396870218764944271067565916201767113109801662405753618637488509386169162327201647927754706902952430,312791155337426099564747707539865103915839867247766081473458391390994195534184722268228517078549027384607069125585392,15700944332681375481074267654834738302412663283,2582562669242502914488349469547023374432449423411610868520825975913209234007025929373418737600224258691792963899272309236,38182514110635902333957751416322508983692056451751257793291705454106984687318508671159130187588229493491874507253,38483182627596004589892503945044414091835619778195235930375837675195000584832677853067285851541789845306589948406,2562385147831254583034768906403886866388490043425935954356913965271941208085671611692998651286829893352974993890499209719,38483182627596004389643719327459093867302334824799725186372288704258803402297527119734186559606738280653894298104,38182514128554680323515757895854399379247029231664411547373676818866518918560569743394742765834462968990589364729,38182514110634261729027943322979942069693967682655225253886725675675627118918023576829355904873816570493581502970,315254232085266467139742326950841204486027879261808870156464847262625923216064457245203686559061920175215142995339771,38182514128554680323515757894640142387853328742318006610523564758003595550392303788496606609526903978057464392188,312791155594315872084196911701851685434932983256500331489130966794034489323870325183410445327638997504574875181885949,38182514110634261729027946804242596938200462770330962281632606378868682700352045660077194156990295658227210234366,312791155741119942577373009775645427254366988819726457700875537728492175851002626802403248607635347676306328499890687]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1149651104720352658568052844243688301979264683219218108103604670251804063913233465872188117143278921334213250002938103287130130912818396305009054557424721663727855336194226213077515699909680471959321848129877573560349511083768850789636019526898128501559889672830238413714409036953838724659914514900070207773724310501444959018875890173691352419381794842881813551686725053516388517876418753707136773145455301269897203920578698580141788269461604894308160533532956501415292016231315150901414782188359270309265671363119349227110050247540794959215812964839934302102332182983951176442073377243759876505897288132302002776517137110101844342722619069586207219542826079461861863022898210477494339304367564605008776261089760503392783914697893960934711613791747454715674419301563279257351972865490689737449643682006551593935836014015298677798198085257569011887094585432106496371210009315159852121165878419519315102937240370415449581113716134654301542195238682984181638856207468831593116282181100776929306899914542377750549674574084960843847036358446126582547735672874200779821649260379880149353530668199027988931186731731896376467564694231791111090829898405385524133230045380419307619580733005715702235872118994990064907193752405886630938763396284601704557509466763197067927269744325846447430636903719986946693533997990294707338641552974579365841007693693001015297201671974020072798264351745784069873375715150774364328900410154490536198330359159946506188178721133946948328954786777311648077648134765605409064566202263503419656178192979437980981403604181399918199548641449594096592429267546616221771463668361676847596091649007269109601500117332669976312558986222745514540800706320136587683045409363283562624327135865264441753623282076183843583127736147894133498183040310427120029196878769308950695607812401424951835861033162584400275105817371370469327774525103328094905068103200992385201919881852703862848649153049287717148864774572745437028127660996471101323053119212984431832499344214226326722444013775260234701243393855761784216245355787929779391355266310208067711117563324564954598251944297523428332731166231982222825889862752763466786206860005232024903232557362355286071333493899834702028085610037011991251253546498321013128275377909880020987866348407615798355326982435309025012455679028173302480728858466990976560897787961943434808897314820165241562472708778160960336954315891785405199701270603010782926188783366039897369374560847534024551309151055618439339636633577069966100034951316008535697406077673168184872088767404968929618017892492990998747734290119619533038387987841623893246492170077615359712914929518966150665712026081278682127134212636702564735509090602490755341182300018088486986499737867135824566831768565614121864462556846667224721435708130539809131960209270403793996573887343482889468927584975664199364709891890410988699420012517224377334389589485961167852400867498001356)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [625545030881890908347464368284828938175027375916346383083393111679471678361313518852192680310660710921942955372685942,69453588510942876721831586145153392309322823534428752787624985098125885691696799711363063911502949194,4660951425692827915688250780347560554959716696401148809935821159428680022096914101561931402106970443329153868,1408686131366137378065264822332142605326358557057578846115018746534836305807441521810150583921562634760024936045852566375977917197160,568963797081644052570446427028322938006668005593621323041905803983243624336773637759251839817421548530541,38182514128550852534496690132750342622697755885623242717519296978030318981966593842063894014066889276792391183215,568963797081644036158779625505363746690327607457623540827100861976892906777169974851527794731370479201155,1408686131779297358557065590580233418800473737304961520384562014641897194753281595458483637414220971096179405160120093388203773504401,4660951431434928659831291474402287027807103547553273051329544209293364027075166606465128445442098737933560805,1408686130622419137657919542512488384103660867151586812281149523714848321816936292833430158541720657859674023431917202542641935395828,173312846941681961609459626083482669574865286005373032911730438311876092536527394590483988394793105016716916446037661468158176247,4660951429520617016234468269886706570154743533952683927329204238725019113354724010798212731260074253564881913,312791155594324831063165671811535933122999620613363671672079427289319434503429101315765369866283530667056727339412479]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 52479338634047938356639005550643665912401934111508319201064105396899193517430517553075585522694640078383394634095105231137824931599445694675653325560299625564587185125627049451655713218658530811263120510995608275455890603181474302871937997257712229986159554950837332312134422132500333565360144936378188776884867887142027031947060186758912341515118734863721906014095706618303947065017921181420270867901493849906059779338912563168674727091497515595648959568314953172331788457223521879189528096432413788103669356219655983258323491874583947841887447068281647510558112332026575266292563843404653741805249075205275384610064832417523875341075594923814286264815690858940953786914975008883878841630053146268832400206115036910156959436814473283559234390607791843917724004865949535587535540937354561161443830578855100131342174229757033268766738504305177073775103027432619583110847283954625979657463974823852173444585489218282143651823621214797424764839806637234389310655996380779512216776399550186596513531110542353259731144728752502758525032524696856743774660773240263219515517103845969184129298151667629252898109062468298611398720192086776586750996670750601592241851733733292428247472496526119006169467533814599439515782951027346921389249713851696691153854919276306738334491645457845024371919737934636870449988116669297961010097887531905059795405171092880784107823415226215544279125287602710108921040500634551341084206313314762625200050736067281543244167176897907015360854528753706556188386467472472030398790927691078481942670818109946977713697430802026646675774436094575406457624977831889831052361940483664999542420225079289828685510078188653432331955646112169623953788178656217576645474693701175923177132682457692896860571068555821112223522168152630169545627073648582373936766856216683646882804076942118886762742970768460404917452995735330557993247683575068257641047201058428559212573079144763797619186344675162902897913812062445474961331151447495149000718947014056641673260972558085384654747346146859929955138490259660040921358594010650648521929888032168056737734266523349715137412098945934028508068456736916420922069072111400770943671382276138511627525708793770571392927688012136155949495918830653394032141272600069559925239683084966900365575327247341682535641844999715109420461461246285859423173408733682666842622498746360399365339744782481372395001721006753671447808430800642297572923136987920100850838219705437459527426865583276298178269969007522641587718432979636045727862291730998502086898628846782603669490039353757577312755600265434454659704557880620987128679780922496445151173027566769623403002661288563674953959548013271000341808563163105660131023384782268640923128020395824946900798613137319050711890225012646845286131062773546489231351015307786685180867983481960736428190536237896811817823646543671434406748253536638509600061149268255611791626918229942199924100261524680284129287335627374642558904505999217169506)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [38182514079275646285318150392607216066229999176918211050994246938405255976616524309601025784763866683075733859331,568963797548903444364559114976404610425866507256048428323051286103611642711391649452859363620599059557402,312791155337426094369326288016237524775673197722566062246933185571944111899450820217202656124904319107657219828722717,4660951431708335024875094746889392938720336151722347620784019281010899779730557918803167214262305634736253983,4660951429520817293564448803418646988815660838717340207619638688325140790575065344720543511916692762718743586,568963797548903444366744706413911175639398852437220358736987378585182020451208117247497018426584465517608,38483182627596004289519327018666433755035692348101969814370514218790704811029951753067636913639212498327546473519,38182514110634261729027939343179793800007129950250835142469892811163497371968018098219404603290281479293452266547,38182514079275646952862990965445247446325631102548536822174201568774663296734996887504879726608614608230546517081,568963797081644037153426098324937031189818313042175279927765129265464383682390354071307432428886907006237,148890736269138178853043160490936642849,343897182870323434972158869027633934642224677637249162504030143345169268307933124287164339106589185522854212958216243726203858242,38182514128550852534496690132628836883181027809942825812347355402401783766889114343518055782891122020642361290104,1140099527357013286049367201143606318353834683593382812631895723528701359835689473518099873478731595099513,568963797081644037153426098324937031108938473040723360543764084004405491661478920803685714985576076258682,1408686130622419089629659689210679798927989009916533584481566912233969039729144256080268992054559474009025169213754717208930016144770,38182514079275646285318150392607216066229999176918211050994246938039746741021908003982696793679139415713246195084,568963797815901823857101300324817105044457799500911363894899275683443738869142059521294450215105377447331,4660951431707867741026930064296296205039123992509673565443805039197720682791786369838600478883971506664222152,312791155741088583963231047458503978617451728803029589537470636897690770162013511210168112973802833734111313275235832,171958756179494517927584982134550307818281014643573353297270825770086966488460851054590253920120253616891638221964743362025205247]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2519141975769562919521193184668456205913019197826210460410375514212346785838776392633201396009062392383034418644357618980421783051882912100545854989728371801738636281591974037062677555847734087106125145135541629120840714926473278545610114249492953095914374295559531736274644326779378085724468228279626088544750624576497441964854856917954554711581430260426694559876453896388615789114261173608475515575449876250819429790464241167252867967139761041596290288560299818252266748646609556487714765196790023683311010630294920509958839340419051993701410979300543578947355323085540253775971087139031138345283948727661379558394023592672367354422397614410091185841404016528022842796271634046571406943970698286933816211774409628246138772362751923751656514243817087507970898588949682681567376102304028828225754821300144538070306552409239334120087316389263580184533908657782577467536278145111166017452693165714203447717031860272232583416272539059412487413042009098456826885782391397303371432219873501550685402092763697232396660046106321494106431143213991499699824928819336681338125714905836928885515972538723492552274769569716830091765290528313575612038741016336666007218357152797283088181314592063847072376314785287360212143603366353942380367424084436392407433489414385893189097106378885050659027851131669388996193756637241694595704998418599754622349477404834284503742328924018008647488819988511187021442445905893593806288088561648624777046330986831521508220570781752124350616889455960923579656474577498371546177536088978044975318198878649381647373027976937880590336903009781826157243248453961787473000474342949708237613989612476632207764119388503371407137466143655128396919901375385946892081547200804168322639003930495536787391482812341924618293517447375485309361455942268115184693264720747025064078631587430144890560575709169838677989209692004496671264552729486368770729862287154887486924405681199659686795104317415746113831202929926708484320215461946375766246059157157214678429608659243834720420402495250772345486309029185031788005236064663703168749367966081778651840691806516020464718175501940342886021548035492443756284396236220893241832376347856093377851037498758333774764980698925658079464679488091121903323126740311087850957335617102465190320440984887384355729677466950833782059634091157270780694473035268363167333572600397904241793562964449382100568468180829886651964656078683199249603939521889417115597900857504947169599915188435214410835760969421967089997711481382106636431354210109550654919557605779708166795021878508182844421219223903409748942692428601524826896738427232863999999889472911044662180920343394381597027639048959721772858365605389879617470341073199053743354560932562455904440585552803630253984811465658730976714773021082975899931529663724174057297114283846265080379463962188891200280943898713606273259803294855061925104339381040870967923389523665858232211856400595877114158236136102926900579379369660521093525150123123419569866092056636327244104117830050130876554708643308671468409164124946081496291132226186536154082601)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8478221253777206430983370920053037106088415973707645427820974976948533466549287851716268204863057]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 82 s15 11776 (Replay.Compact.unpack 82 11776 193153080680325839689833517358852755020625993496106277769554717412828304366275368973361829310320570592962784620904177973048222459483288976878831786903796270947296647365776895979357553550305332930826988683923224625700536623391693641731671078079216400517331270720208788503084354509450295452779337186596505457673604459060431416568977229165828808371271936470017286743276071254680028460189510770984394527965370558009754375039856051807870056000384971109)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967235109661292407076190416386172208157232905486877954670600 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 11857
  rw [show get s16 11857 = 32566525340634699967235109661292407076190416386172208157232905486877954670600 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967235109661292407076190416386172208157232905486877954670600)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b16 : f 16 = false)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b39 : f 39 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967235109661292407076190416386172208157232905486877954670600 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967235109661292407076190416386172208157232905486877954670600 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=32 ∨ z.val=41 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=79 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b16,b20,b22,b36,b38,b39,b48,b49,b60,b61,b62,b63,b65,b76,b77,b80,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b16 : total t p u 16 = false := by
    have eq : total t p u 16 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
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
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j13.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b80 : total t p u 80 = true := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b16 b20 b22 b36 b38 b39 b48 b49 b60 b61 b62 b63 b65 b76 b77 b80 b86 b112 b113 b125 b127
