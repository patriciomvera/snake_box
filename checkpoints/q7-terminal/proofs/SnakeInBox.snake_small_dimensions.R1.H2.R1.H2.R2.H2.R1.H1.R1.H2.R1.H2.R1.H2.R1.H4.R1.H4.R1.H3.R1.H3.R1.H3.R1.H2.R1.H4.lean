import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72020360470531) (leaf 72022507954179))) (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 7147429601283) (.fork (leaf 37933755179011) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (leaf 4342021)))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 21441483431939))) (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4342023) (leaf 13745036271623))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 653673446876986924340606976004) (leaf 653673445696395303623195672580)) (.fork (leaf 18143619719177) (leaf 4227337))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 43433863553039))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43433863536647) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 29138736029701))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 683387635040142857783157604356))) (.fork (.fork (leaf 4243733) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 47830836371463)))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 84114854322197)) (.fork (leaf 84114854322185) (leaf 35737953378329))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342043) (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 4243741) (leaf 4325661)) (.fork (leaf 18144022454287) (leaf 34636831121435)))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 34636696870927)) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (leaf 35736342700049))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (leaf 4342049))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4374821)) (.fork (leaf 30239724216359) (leaf 25841275035655))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (.fork (leaf 57728185999397) (leaf 57728185999369)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 32438747504683))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 4243755) (leaf 4292907)))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053773)) (.fork (leaf 95111044505637) (leaf 95111044505613))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95115071037453))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 4292909))) (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 34637770743847) (leaf 61026049810471)))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 61027123585063)) (.fork (leaf 96214716899367) (leaf 61027123585039))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 64325255864341))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 58] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4374837))) (.fork (.fork (leaf 34638307680295) (leaf 35737953558581)) (.fork (leaf 31339772813353) (leaf 35737953558569)))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 34638576050203) (leaf 67624193450011))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 35738221977645) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4211007)) (.fork (leaf 4292927) (leaf 4358463))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356260897) (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 48933972287557)) (.fork (leaf 51132995575877) (leaf 4342085))) (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 43435608825863) (leaf 56630687899719))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 48934106505287))) (.fork (.fork (leaf 57729259986953) (leaf 57730333745161)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 62129454063689) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 51, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241))) (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 44535523156043) (leaf 822053845287203943693542785036)))) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4292941))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245))) (.fork (.fork (leaf 61028197556295) (leaf 61028197556239)) (.fork (leaf 61028197523471) (leaf 827006209981051255051862458382)))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 44535523156041) (leaf 62127843434573))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 62127843434569)) (.fork (leaf 44535523123217) (leaf 62127843434513))) (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 841863304062557166928214392852) (leaf 4342101))) (.fork (.fork (leaf 65427317907479) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815667870933741150711365654) (.fork (leaf 4211031) (leaf 48934106603593))) (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 48933972287513) (leaf 67626206978075)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817037) (leaf 68725718605901)) (.fork (leaf 68725987057741) (leaf 68725718556749))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 866625127531766708720460546078)) (.fork (leaf 4211039) (leaf 4366867))) (.fork (.fork (leaf 124801751228515) (leaf 124801348558915)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 64328477483107) (leaf 57731139264581))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731139264549) (.fork (leaf 61029942616163) (leaf 57731273482279))) (.fork (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)) (.fork (leaf 4276583) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (.fork (leaf 891386950410702958152473182248) (leaf 4260201)) (.fork (leaf 4276585) (leaf 67627415068771))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61030076801099) (leaf 61030076801067)) (.fork (leaf 67627146567755) (leaf 62129722712109))) (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 62129856929871)) (.fork (leaf 62129856897103) (leaf 69826572574799))) (.fork (.fork (leaf 62129856700463) (leaf 62129856913489)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (.fork (leaf 65428660183123) (leaf 67627683438675)) (.fork (leaf 68727329415221) (leaf 68727329300565))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076))) (.fork (.fork (leaf 4325749) (leaf 926053502972490749277473783862)) (.fork (leaf 4211063) (leaf 4301323)))) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (leaf 137997098901611))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 43, 27, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4292989)))) (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4391293) (leaf 4235779))) (.fork (.fork (leaf 70927023841393) (leaf 70927023743041)) (.fork (leaf 70926889525313) (leaf 70926084087873))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 960700713901814876047806603268) (leaf 4505989))) (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 91818415939715) (leaf 83022725570691))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (.fork (leaf 109411541508227) (leaf 84122371432583)) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (leaf 110511187370117))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 4407695) (leaf 4456847))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489615) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 101716973527189) (leaf 119311307055253)) (.fork (leaf 134704470073493) (leaf 100615985504407))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 101717107744919))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441272983) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))) (.fork (.fork (.fork (leaf 1010224360840251973481320841352) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (leaf 120407060602907))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477)))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319))) (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 100617059360903)))) (.fork (.fork (.fork (leaf 101717107876007) (leaf 97318121824393)) (.fork (leaf 128104447402121) (leaf 128104447385737))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 97318390243373))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 103915459813421)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 4506031) (leaf 97318524526761))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 97318390276241)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4555189))) (.fork (.fork (leaf 100617327796375) (leaf 105015642742935)) (.fork (leaf 135801968320663) (leaf 1084509830362486425114991837238))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 136905775063223)) (.fork (leaf 4407735) (leaf 4522423)))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136901614182553) (leaf 103915996946589)) (.fork (leaf 140200551866543) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 117111478853765) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 4407751)) (.fork (leaf 4587975) (leaf 128107132035209))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (leaf 123710025113807))) (.fork (.fork (leaf 123709085573321) (leaf 123709085573265)) (.fork (leaf 123709085524113) (leaf 1148880899717676649354309533776))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587985) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242))) (.fork (.fork (leaf 4407763) (leaf 121510330785877)) (.fork (leaf 134705007206597) (leaf 121510330671189)))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 123709890961621)) (.fork (leaf 136905641107669) (leaf 4473301))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135804653068375) (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486))) (.fork (.fork (leaf 4407767) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043081))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 122610379350171)))) (.fork (.fork (.fork (leaf 121510733439131) (leaf 123709890978005)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 1178595087880760525202285363292) (leaf 4424157))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440541) (.fork (leaf 140202833862875) (leaf 140202833862871))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 141304358772959) (leaf 123710025212121)))) (.fork (.fork (.fork (leaf 123710025179345) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 4424161)) (.fork (leaf 4489697) (leaf 4522465))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 136904835915977)) (.fork (leaf 136904835915945) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 136904835670185) (leaf 138004750229731))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 1223157303181730225354450518126))) (.fork (.fork (leaf 4407791) (leaf 4530727)) (.fork (leaf 134706483716307) (leaf 134706483716275)))) (.fork (.fork (.fork (leaf 135805995344083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104933028053))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 140204444672231) (leaf 140204444672215))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 141304358969591)) (.fork (leaf 136905775554793) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (leaf 4588025))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 140204578857083))) (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (leaf 140204578660475)))) (.fork (.fork (.fork (leaf 140204578398331) (leaf 139105067245789)) (.fork (leaf 4465183) (leaf 140204578693311))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (leaf 4489727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522495) (.fork (leaf 141304358969569) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1679437)))) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1892455))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1957999)) (.fork (leaf 1974385) (leaf 2007157))) (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2089087) (leaf 2105473)))) (.fork (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 99515533533201) (leaf 117107719839761))) (.fork (.fork (leaf 99516070404121) (leaf 98418035154991)) (.fork (leaf 99517546799151) (leaf 138000991215671))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 41 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 22 24 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (.fork (leaf 12080734260) (leaf 548875)) (.fork (leaf 14227767307) (leaf 9866182672)))) (.fork (.fork (.fork (leaf 92368640737296) (leaf 109960827043856)) (.fork (leaf 1204259) (leaf 11275493416))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 1204291) (leaf 13422977096))))) :=
  ⟨⟨⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 11274616867) (leaf 12080930868))) (.fork (.fork (leaf 548899) (leaf 14227767331)) (.fork (leaf 14228414548) (leaf 95668786282536)))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 11274838056)) (.fork (leaf 116559507521576) (leaf 98967723868206))) (.fork (.fork (leaf 11677491246) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 13087703092))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 32 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩,⟨(jointC h 16 1 41 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩,⟨(jointC h 19 0 41 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116560312827956) (.fork (leaf 13422362691) (leaf 14227767363))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2433163) (leaf 2465803)))) (.fork (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 3022859) (leaf 3022987))))) :=
  ⟨⟨⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121163) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3350667))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3530891) (leaf 3580043)))) (.fork (.fork (.fork (leaf 3596427) (leaf 3940363)) (.fork (leaf 3940491) (leaf 4136971))) (.fork (.fork (leaf 4137099) (leaf 19932512272)) (.fork (leaf 24764350480) (leaf 32280543248))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 26 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891155984) (.fork (leaf 2433171) (leaf 2465939))) (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2728083) (leaf 2810003)))) (.fork (.fork (.fork (leaf 3022995) (leaf 3121299)) (.fork (leaf 3285139) (leaf 3350675))) (.fork (.fork (leaf 3481747) (leaf 3530899)) (.fork (leaf 3580051) (leaf 3596435))))) :=
  ⟨⟨⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩,⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3743891) (.fork (leaf 3842195) (leaf 3858579))) (.fork (.fork (leaf 3940499) (leaf 4137107)) (.fork (leaf 2236451) (leaf 2236579)))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2465827) (leaf 2531363))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331))))) :=
  ⟨⟨⟨(endpointC h 8 1 35 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2727971) (.fork (leaf 3022883) (leaf 3023011))) (.fork (.fork (leaf 3121187) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3350691)))) (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3580067) (leaf 3596451))) (.fork (.fork (leaf 3743907) (leaf 3940387)) (.fork (leaf 3940515) (leaf 4136995))))) :=
  ⟨⟨⟨(endpointC h 16 0 37 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 47 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137123) (leaf 18322096168)) (.fork (leaf 19932708904) (leaf 21543321640))) (.fork (.fork (leaf 22080192552) (leaf 24764547112)) (.fork (leaf 25569853480) (leaf 26912030760)))) (.fork (.fork (.fork (leaf 33891352616) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 21543370798))) (.fork (.fork (leaf 22080241710) (leaf 24764596270)) (.fork (leaf 25569902638) (leaf 26912079918))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩,⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩,⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 32280789038))) (.fork (.fork (leaf 33891401774) (leaf 34294054958)) (.fork (leaf 18322194484) (leaf 21543419956)))) (.fork (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 22482944052) (leaf 24764645428))) (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 30670225460) (leaf 32280838196))))) :=
  ⟨⟨⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 62 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891450932) (leaf 2236483)) (.fork (leaf 2236611) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2531395)) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (leaf 2744387))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3121219) (leaf 3285059))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩,⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481795))) (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3596483) (leaf 3743939)))) (.fork (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4137155) (leaf 18322358344))) (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 24764809288) (leaf 26912292936))))) :=
  ⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 1 26 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 33891614792)) (.fork (leaf 18322456660) (leaf 19933069396))) (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 24764907604) (leaf 25570213972)))) (.fork (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 32281100372) (leaf 33891713108))) (.fork (.fork (leaf 18322473046) (leaf 21543698518)) (.fork (leaf 24764923990) (leaf 26912407638))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72020360470531) (leaf 72022507954179))) (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4268551)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))))) (.fork (.fork (.fork (leaf 7147429601283) (.fork (leaf 37933755179011) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (leaf 4342021)))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 21441483431939))) (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4342023) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (leaf 40134926082057))))) (.fork (.fork (.fork (.fork (leaf 653673446876986924340606976004) (leaf 653673445696395303623195672580)) (.fork (leaf 18143619719177) (leaf 4227337))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 43433863553039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863536647) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 683387635040142857783157604356))) (.fork (.fork (leaf 4243733) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 47830836371463)))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 84114854322197)) (.fork (leaf 84114854322185) (leaf 35737953378329))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 4243741) (leaf 4325661)) (.fork (leaf 18144022454287) (leaf 34636831121435)))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 34636696870927)) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (leaf 4342049))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4374821)) (.fork (leaf 30239724216359) (leaf 25841275035655)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (.fork (leaf 57728185999397) (leaf 57728185999369)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 32438747504683))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 4243755) (leaf 4292907)))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053773)) (.fork (leaf 95111044505637) (leaf 95111044505613))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95115071037453)))))) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 4292909))) (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 34637770743847) (leaf 61026049810471)))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 61027123585063)) (.fork (leaf 96214716899367) (leaf 61027123585039))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 64325255864341))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4374837))) (.fork (.fork (leaf 34638307680295) (leaf 35737953558581)) (.fork (leaf 31339772813353) (leaf 35737953558569)))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 34638576050203) (leaf 67624193450011))))) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 35738221977645) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4211007)) (.fork (leaf 4292927) (leaf 4358463)))))) (.fork (.fork (.fork (.fork (leaf 35738356260897) (.fork (leaf 70922862583841) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393)))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (.fork (leaf 802244386511814691661852196868) (leaf 48933972287557)) (.fork (leaf 51132995575877) (leaf 4342085))) (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 43435608825863) (leaf 56630687899719))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 48934106505287))) (.fork (.fork (leaf 57729259986953) (leaf 57730333745161)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 62129454063689) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241))) (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 44535523156043) (leaf 822053845287203943693542785036)))) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4292941)))))) (.fork (.fork (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245))) (.fork (.fork (leaf 61028197556295) (leaf 61028197556239)) (.fork (leaf 61028197523471) (leaf 827006209981051255051862458382)))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 44535523156041) (leaf 62127843434573))))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 62127843434569)) (.fork (leaf 44535523123217) (leaf 62127843434513))) (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 841863304062557166928214392852) (leaf 4342101))) (.fork (.fork (leaf 65427317907479) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710))))))) (.fork (.fork (.fork (.fork (.fork (leaf 846815667870933741150711365654) (.fork (leaf 4211031) (leaf 48934106603593))) (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 48933972287513) (leaf 67626206978075)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817037) (leaf 68725718605901)) (.fork (leaf 68725987057741) (leaf 68725718556749))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 866625127531766708720460546078)) (.fork (leaf 4211039) (leaf 4366867))) (.fork (.fork (leaf 124801751228515) (leaf 124801348558915)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 64328477483107) (leaf 57731139264581)))))) (.fork (.fork (.fork (.fork (leaf 57731139264549) (.fork (leaf 61029942616163) (leaf 57731273482279))) (.fork (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)) (.fork (leaf 4276583) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (.fork (leaf 891386950410702958152473182248) (leaf 4260201)) (.fork (leaf 4276585) (leaf 67627415068771))))) (.fork (.fork (.fork (.fork (leaf 61030076801099) (leaf 61030076801067)) (.fork (leaf 67627146567755) (leaf 62129722712109))) (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 62129856929871)) (.fork (leaf 62129856897103) (leaf 69826572574799))) (.fork (.fork (leaf 62129856700463) (leaf 62129856913489)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (.fork (leaf 65428660183123) (leaf 67627683438675)) (.fork (leaf 68727329415221) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076))) (.fork (.fork (leaf 4325749) (leaf 926053502972490749277473783862)) (.fork (leaf 4211063) (leaf 4301323)))) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (leaf 137997098901611)))))) (.fork (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4292989)))) (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4391293) (leaf 4235779))) (.fork (.fork (leaf 70927023841393) (leaf 70927023743041)) (.fork (leaf 70926889525313) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 960700713901814876047806603268) (leaf 4505989))) (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 91818415939715) (leaf 83022725570691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (.fork (leaf 109411541508227) (leaf 84122371432583)) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 4407695) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4489615) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 101716973527189) (leaf 119311307055253)) (.fork (leaf 134704470073493) (leaf 100615985504407))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 101717107744919)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441272983) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))) (.fork (.fork (.fork (leaf 1010224360840251973481320841352) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (leaf 120407060602907))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477)))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319))) (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 100617059360903)))) (.fork (.fork (.fork (leaf 101717107876007) (leaf 97318121824393)) (.fork (leaf 128104447402121) (leaf 128104447385737))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 97318390243373))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 103915459813421)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 140203773124783))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 4506031) (leaf 97318524526761))))) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 97318390276241)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4555189))) (.fork (.fork (leaf 100617327796375) (leaf 105015642742935)) (.fork (leaf 135801968320663) (leaf 1084509830362486425114991837238)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 136905775063223)) (.fork (leaf 4407735) (leaf 4522423)))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857))))) (.fork (.fork (.fork (.fork (leaf 136901614182553) (leaf 103915996946589)) (.fork (leaf 140200551866543) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 117111478853765) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 4407751)) (.fork (leaf 4587975) (leaf 128107132035209)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4587977) (leaf 123710025113807))) (.fork (.fork (leaf 123709085573321) (leaf 123709085573265)) (.fork (leaf 123709085524113) (leaf 1148880899717676649354309533776))))) (.fork (.fork (.fork (leaf 4587985) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242))) (.fork (.fork (leaf 4407763) (leaf 121510330785877)) (.fork (leaf 134705007206597) (leaf 121510330671189)))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 123709890961621)) (.fork (leaf 136905641107669) (leaf 4473301)))))) (.fork (.fork (.fork (.fork (leaf 135804653068375) (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486))) (.fork (.fork (leaf 4407767) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043081))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 122610379350171)))) (.fork (.fork (.fork (leaf 121510733439131) (leaf 123709890978005)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 1178595087880760525202285363292) (leaf 4424157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440541) (.fork (leaf 140202833862875) (leaf 140202833862871))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 141304358772959) (leaf 123710025212121)))) (.fork (.fork (.fork (leaf 123710025179345) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 4424161)) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 136904835915977)) (.fork (leaf 136904835915945) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 136904835670185) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 1223157303181730225354450518126))) (.fork (.fork (leaf 4407791) (leaf 4530727)) (.fork (leaf 134706483716307) (leaf 134706483716275)))) (.fork (.fork (.fork (leaf 135805995344083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104933028053))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 141304358969591)) (.fork (leaf 136905775554793) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (leaf 4588025))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 140204578857083))) (.fork (.fork (leaf 140204578791643) (leaf 140204578791611)) (.fork (leaf 140204578791547) (leaf 140204578660475)))) (.fork (.fork (.fork (leaf 140204578398331) (leaf 139105067245789)) (.fork (leaf 4465183) (leaf 140204578693311))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (leaf 4489727))))) (.fork (.fork (.fork (leaf 4522495) (.fork (leaf 141304358969569) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1679437)))) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (leaf 1892455))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1957999)) (.fork (leaf 1974385) (leaf 2007157))) (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2089087) (leaf 2105473)))) (.fork (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 99515533533201) (leaf 117107719839761))) (.fork (.fork (leaf 99516070404121) (leaf 98418035154991)) (.fork (leaf 99517546799151) (leaf 138000991215671))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (.fork (leaf 12080734260) (leaf 548875)) (.fork (leaf 14227767307) (leaf 9866182672)))) (.fork (.fork (.fork (leaf 92368640737296) (leaf 109960827043856)) (.fork (leaf 1204259) (leaf 11275493416))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 1204291) (leaf 13422977096))))) (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 11274616867) (leaf 12080930868))) (.fork (.fork (leaf 548899) (leaf 14227767331)) (.fork (leaf 14228414548) (leaf 95668786282536)))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 11274838056)) (.fork (leaf 116559507521576) (leaf 98967723868206))) (.fork (.fork (leaf 11677491246) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 13087703092)))))) (.fork (.fork (.fork (.fork (leaf 116560312827956) (.fork (leaf 13422362691) (leaf 14227767363))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2433163) (leaf 2465803)))) (.fork (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 3022859) (leaf 3022987))))) (.fork (.fork (.fork (.fork (leaf 3121163) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3350667))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3530891) (leaf 3580043)))) (.fork (.fork (.fork (leaf 3596427) (leaf 3940363)) (.fork (leaf 3940491) (leaf 4136971))) (.fork (.fork (leaf 4137099) (leaf 19932512272)) (.fork (leaf 24764350480) (leaf 32280543248)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33891155984) (.fork (leaf 2433171) (leaf 2465939))) (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2728083) (leaf 2810003)))) (.fork (.fork (.fork (leaf 3022995) (leaf 3121299)) (.fork (leaf 3285139) (leaf 3350675))) (.fork (.fork (leaf 3481747) (leaf 3530899)) (.fork (leaf 3580051) (leaf 3596435))))) (.fork (.fork (.fork (leaf 3743891) (.fork (leaf 3842195) (leaf 3858579))) (.fork (.fork (leaf 3940499) (leaf 4137107)) (.fork (leaf 2236451) (leaf 2236579)))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2465827) (leaf 2531363))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 2695331)))))) (.fork (.fork (.fork (.fork (leaf 2727971) (.fork (leaf 3022883) (leaf 3023011))) (.fork (.fork (leaf 3121187) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3350691)))) (.fork (.fork (.fork (leaf 3481763) (leaf 3530915)) (.fork (leaf 3580067) (leaf 3596451))) (.fork (.fork (leaf 3743907) (leaf 3940387)) (.fork (leaf 3940515) (leaf 4136995))))) (.fork (.fork (.fork (.fork (leaf 4137123) (leaf 18322096168)) (.fork (leaf 19932708904) (leaf 21543321640))) (.fork (.fork (leaf 22080192552) (leaf 24764547112)) (.fork (leaf 25569853480) (leaf 26912030760)))) (.fork (.fork (.fork (leaf 33891352616) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 21543370798))) (.fork (.fork (leaf 22080241710) (leaf 24764596270)) (.fork (leaf 25569902638) (leaf 26912079918))))))) (.fork (.fork (.fork (.fork (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 32280789038))) (.fork (.fork (leaf 33891401774) (leaf 34294054958)) (.fork (leaf 18322194484) (leaf 21543419956)))) (.fork (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 22482944052) (leaf 24764645428))) (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 30670225460) (leaf 32280838196))))) (.fork (.fork (.fork (.fork (leaf 33891450932) (leaf 2236483)) (.fork (leaf 2236611) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2531395)) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (leaf 2744387))) (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3121219) (leaf 3285059)))))) (.fork (.fork (.fork (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481795))) (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3596483) (leaf 3743939)))) (.fork (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4137155) (leaf 18322358344))) (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 24764809288) (leaf 26912292936))))) (.fork (.fork (.fork (.fork (leaf 28925558856) (leaf 33891614792)) (.fork (leaf 18322456660) (leaf 19933069396))) (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 24764907604) (leaf 25570213972)))) (.fork (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 32281100372) (leaf 33891713108))) (.fork (.fork (leaf 18322473046) (leaf 21543698518)) (.fork (leaf 24764923990) (leaf 26912407638)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,513829190448619188720340996,62721974620447916003341,29856974738307892275596510602104847,1862084285640941804983915515923,19959713518988996835090832587165718,334986226650931677965469319433167835163,43974660955555465882030788471492644,204715715923834479875035254791665913895,26611551468874179003327384360587304,180786690887054981592196098807461842985,2795589178279578608743152335584827031729545696354209435701,42512821916204311943080085215842358,38944762048520955777485351886524473,180786690887057399296261342489443831867,225985959915699185630443369616426799164,4496476306026850073976747790398,29856974738307891843248747082846274,22068687851214777970012097658523720,180781498580256658232740009300354928714,43567269502090665129625028923592780,17525824332698954829484502415052880,4753999269073820604872522731602,139864739923,145237708884,110339657814,281815159004971260743622292214492958808,3644650234838908665822849798233,147387617370,42269670743487100654289191162679388,29856974738307892383682901658996829,2308629782568823610469485178274284269998174,2951377208353343733151826251871,129667010657,139865002082,149533528163,146311647332,281811264772426257750606996552715341926,139864215655,142013272168,3644632100508856551023087980649,1287211731688800043706501192404475069912759643485245547,42918648374063510722972253082226797,3288099320137791868688260272238,3288099321908733349556975439984,162180745131974368052331511499049046133,26611640623527778859129845882032246,220668398984603230484223859161219600505,20202993461656632660168403024515201,196739374274607258476056057037340283010,212692057483891333409445140783845380227,212692057483891333409445134186775613572,212692057483963869696491774885640048773,419653683581093801638463297231212977173411057318637318630928715992,281815159004983351034998308820271501534,169496772555090559712900302500565553390,34401264525765547754731697400451312,571203542558071464007588587460501679879946640682827228298427748307463082875195961114123865589253742367097,26936109646286007343011323707789690,43162096766047774152942870219264379,165507141456402981201559772314710315392,51428123552058460185351023827158749322172811344506701954290056,4679299420635988565978506776620871274921812308595044347200947787842296863131455679067019032334183066398462435,87696655274242188754266353110627350017009496658407,1621942322746290948018196702009271199249910312317008221380680173884621007042922943166531435252284840909566949327131665995102116212792874376466943]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 13681619136292989778457476152086602457819062929653229637494931419126287008218692121805118656072862334363084185563889519368495225399536102266971385442556391258747543478043679716152420188039547722345595272889153842821997964537816420390336353022588371078367850717795481323938864203977834603053716235231904372559643130302223604681577227553900682635838731069188246910487704949659559533861476656351327949816578251451371088273201540445213388501519244103440319592194021928994870003628840015578843088787336720522626081718127378821579959617729074883208980545776404039825014607971069614865413698276510497865970009359833833337073262695831626177381228727458407283570309980512852463771933391106370110266319054187932605793181829815505880627025328844928843537786834620297063539506355898534690440904202325573706633419725078493389512657391932237582187451772756668528654929335525257123422324162354160340845911376471140542722897863475587232432448774208115920866779908262591843426123404253002085852485013531833421572212134432569440729374573754598306166424609047516265756198082111563925882538992020298035390600414974067761201222797138714257143245445207471404870794926502219182661671080390352346342981714221065532721011428466289972961150866225848002053437017472581166709793435492285114840369860191253555439619515026741476923068843374518739040471061158642357036621782503330422548398282912432325016342370662903921457171431780636947055171326398852279440542967539121528833191210336221067852603578564789113899823935943927515008673685056925845772337374557688815875134919272344106415947346077238961173561197506452281000392968534331964959198008176860483913504751387843275017859973783034909737173645789357427565109521310159062111973561030292520674033293034796939999375272526620159721585796393383152805807409638848335287308489201488901327919387849334437548764008086543570098317181583563286575513230110074758906990781257906808034053938077192169346569067269124557912884001546989270515507359086126437854323648877757258718150792770366367776559099758242491232127025944924110012456763187920366229954640905414861748405440621768851129845340473927506263307459121264141540276594324247515174747808342875857301018017010112150474753580853371613638139959884018763401142277720491433356204668525092709152523482884622218209945185769637858054879775793248265913394787303079139282914359952721655802080764026230023147583813085040831084320194746954374762149596122547884467062163686149837630037251952956925053543771120591008617502380500576534438872945021866006201391995684125535085111990895069870197462740433154354198428011053389029326719211458269853933348130168304686390703190625940901777340064695613980810146871250478583859094074121412664584027587343482069523781342354430121985557078935236304404642335591058827727490283398984506769986933862304465754912103772978378482619550487490335256175780580857177172349463420603961002052496038317393704709457458225869630357498091283319077321499885584893365958491523194148485365417791704477155754510441350373585851918592031977506813191196556517859240004290204957387785467328261624509893814)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43242750948432238402841872903017003,180786690857339584946068513693184037420,271180037251692689122488069898568995478,271179793743935201531046476141237637783,4199373111202938668743448072856,334986226650931677965451236856615932574,265862475835286759219624245176182510240,2911758290802637286683556647585,289791500535351403257753963260164870821,1414231471828746273086999965950646787480546634448416265316630773469619781472084636711202460323903515784779239654586914402952298992295,38944752137747086612768778280243881,172635677713449069317580377960171143538118895135861485499425435408584628400367118005327977801776142529795537337752578136381428395,180786691213871151963536491380830638765,40891863459700451058728490971697839,289791500822561956476607493682885169841,42594189297145527381072347183256250,35374632025900666463176820036080316,29856974723800339286011030179058369,212692057454238801643915383324452229828,41945152189828673927506035142103758,30830530399281991810323858977592019,4199313873395037688543783949014,676029001627746631815709434142066837342047031360606667977340302685170509135809218713080469774208132892900620228465368,2911758290802529200292499755737,29856974723799453788243500499112667,265862475865002157194043504385235358434,180786690887057403723516010550748517095,212692057483966287548185071534948651754,42837340469862738669863241236419311,43486615319706200879726026239841013,679722939708658614242661589291418219291947201678222088843258674895528295249994955970613768536600935767252780099670779,45434994447018386152554990564086524,138791064317,138792375038,138790802175,138791588608,138792112897,138792243970,138792637187,138793423620,41944676733798531495709248820712197,41944914447302065171209562179834630,5120248157181329974775091892999,139867362056,139863954186,139865789195,5159862238438462143571863868172,145238496013,145239020302,145240331023,145236661008,145237971729,145238889234,145239806739,666178500078648012012639674117030933890777096542990306310353229334109078692934916060226903210486903982698963230888724,666178500078648012013440669256993852046451041303999591551151449037818828391042789822940114511484246015725501728002837,146312958743,671103750853197321914174554129548885616412063951798487143846766009639793914372067386653686492347518437799791729677080,44218049870799285927118155486925593,140938351387,140939399964,140940448542,42593713841115384949275560861864735,142011306784,142013141793,142014452514,42918232394773811676058716882440995,42918707850803954107855503203832612,143086883621,143085048614,143085572905,143086752554,143087014699,143087276844,43242988661935772078342186262139693,144159970094,144158790447,43568240126875587017214257424110384,147384472369,147386438450,147384996659,147386045236,148457952053,148458738486,148459787063,148458935096,680954252402295941717244314154584789067681998769414848810833839360701224357246370039507253056068747348001448727253818,149531956027,149534315324,150605697853,150605435710,150606222143,690804753951394561520314074179620692518951933587031210477820912711762654800120672692360819619789976258203105724830529,42269848960903835281478738002481986,42594367514562262008261894023058243,43243404621879115461828206064210756,43243424431337890851080237217977157,42837994143311386508185462827782982,42270086674409139736314939791774535,43162037289307330768059620097659720,42513000181990477314493308056507209,8762595218031459531729805416698698,8762595218031459531729811590746955,42269611266746657269405941041075020,42595338120010274713030112283136845,44866631331544772338139712624661326,45515668438861625791706024665813839,44217831937731452542039522345358160,34401264526974030852492955592594257,26936753373896771997326899487871826,4700815753673510551616470768217289837330587293212973781507518681274639014877501209481313452846610235738046645208361309011,4700815753673510551616470768217288842684114473639689470743022387632958813965199614785878571918656449419052620141610242900,2931520601028285667213412930389,32291636424574613711617968346075990,3763492480381300689683561190232,2614577723545570838075144278873,3466384448821147227396076671834,3644650234838872628229737812827,4753961791930654664802058638172,4753999269073784576075503768413,4516285765982939033117443494750,4516285765982939033116906623839,3941850147122770305940413682528,3307908780684068547398021354337,3307889435804919377075756274530,3307908778618033211142551573347,2931567749578026538715247285092,2931509719957967308410813944677,3248480404358026903089242706790,3248480404358026903088705835879,3347527697054273456135469601640,3684254645279851767947855532905,3704068939906147500669728920426,5051104882929962842485103203179,3565412399737351657696087249772,4516285765982939033117445460845,4516266421989107470946063881070,3288099321908733349558586053488,3288099321908679299764377228145,4753999269073820613670763238258,4199315081582879438439014732659,4199373110022220940639400629108,4199373111202938668743985861493,4892629212726920901417802077046,4714380351523042100809141457783,4595523598870706597417238139768,2733473164185245202239662986105,3644650234838908665829292249978,3307908780684086572791647114107,3307908780684086572792722690940,3149471793893482829642153792381,2931567749577900431328611144574,2931567749578026538715785073535,2931567749578026538715784156032,3248480404358026903089244672897,3248461060364195340917863093122,3248480403177309174984658391939,3248480404357900795702069695364,4496476307207549781085215986565,281816538684205374286563181400411247494,24015492156778941549673108507726727,26936159182022499016046890506032008,4753998063689829875798022034313,34400789156790314666822143133881226,29856974740725743464459209144701835,4199373111055364716153771660172,24015492193046716318264766279848845,34401264525766285732600836907078542,26936277996459205673996728802874255,26936278003712760627722096963097488,40891863459700451058748290502497169,244597423605431251003163463579737822098,172635677713449067513899674389046705124027240952030622434958011885775582625880257664546261370204583509082799936747156962193544083,157130338340917974085266258838436898182709917422484,58465641185927091345972810622146091599188801688469,265862475865004575045682733644121641879,26611551472501989533895802172478360,3211666669366701461346791100682493295813825435,354244615838900883189965544579389297565,34401264525766285750615235419706271,244588336937369961579110928389862036384,285803330275256584802972368094839116705,1481023850745019859579198114395175669470115,3288206918668078472369946366884,29856974740727514964384231824331687,5457334272644284514409458121537169039869755970871734569205962984847789351839143914893433656586310426120162309202870637481,24578585761781500151157623308024222987442315610540898387005845596187502876697254179862742258528789077702784815974919239998301395663033261,10055269136043031578365846393591809650463345136888830918424828312284086936252435909340390358597856232927761327,1742373338559495459771904199387447418688432,2874788520043643710325391624171279861748657,212692057483963869696599885472127685554,2341268975356205881830385713793776831861683,5538029581334500407836205595662263160942507400231865925312451827732899833610466374548850790108211302848319866172994589620,38944762048520955687397962955101109,5659072544369824247976326806849904342551712359270735777476388985070742690892505805547115416043217763696877827359217128375,285799435537612702230394078295844393912,212692057483963869696491781488079016889,3763633938869511260075741549499,175397146440018657051985400766827420561547909272508,829430722490879618731146630074117024735892011835123750618359796670,3644650234838800511252675728321,30830530399283615249887734573470658,1287211731689061390534399006215223190654449637381280708,38944762048524497642419495325668294,26611551471292768566371595600466888,334986226650931676194563843172215821258,34401264526975211570229864594412491,41378651200962698327502338215842765,26936109645077081523396694264648654,26611551471292768566375994720818127,26611383109028836191610010159289297,334986226650931676194744017943636218835,38944762048524497642430492320994261,5659072544369824247974412895679452713540227886030109830904418367023927507387438514551314089839927532910966843416049193943,3644650234838314113696827479001,26286993318060046824709804441834458,26611551471292768548348385963545563,334986226650931677965469251263178478556,3288099320875715681430851163101,34401432944849288871359028661457887,5578377235679608354547665421554358592467424580004196596128460262132032269199412227219137672549923225678594869291900834785,172635677713455226933562632818764799791700534046021467762897630117284675491418609706678108250664322953085571677242553060875670499,281815159470450015765102546134716814308,34401264526974473646414915732411365,334986145461851586930250754379193521127,829430722490882611886499883763293505882429414782748005968207811560,24014927625896553688260121381278700,573830048055848457374901669812782091078832848639550191908660420831040855636895350866732490886069112320823270689575918,265862475855098635551324661907001447407,751327671079381300143742187551609514912241527158019056,34401264547527393225536329593558001,180786690887019922300633359198328099827,5268825141150053860269454463988,341258444614200906683808091031364788934652587824747510,24015403004543931401038843735184375,29856826164950110498593756398719993,29856974723799896564157659196331003,3049099504547007381474554782094345973371901,334986226591506925170187436274468262910,2931567750906282192812317611007]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 15367971745299469412298758418262825031090331324301463648715388300624744046595902817885147623605743031554123208433707749481236298564702447882820905083390462699420933481290785571238718135149532720891085565885441000676114078615442998440543335616772683106388001088548176583739610277552109904650124777412357565376394374283959496600391387024623555671854937229715450050565505834442926951275003453318686786707318786868864883195562962949404764806027599550189171313913113145513458972634375174972279756514985903066448359649652862088164028987407133584029818134499592985452839775967239543686477905700449013758860882153632933040033763281745506828802927524750044471899219352058447535689194626790153829835372654404379648114108793523534497872047194695433354480680879388214862872952673082317276224959093855592764645983792033524146958637264800247561985777732118923702339755804944676437867284560329448675210818398417906458522341329912549315060771543833077967444065318730684755893220795200065014441211903855219264821521449331417435878109596672814133719194875431973583907291896389296367789053978737927704987093574975587595922158128818429093333697321373482778641188628036969407765300744399066120749484532213998394477411113777289625778633430534299705270157266952718826922003861656422439648663301144423932933973152992924025005174390779083812971048393935867710137978113419200989545141249837488264132419487749440337012506317844347768779195951989271268310879618081796058055387029953598043570933156378414985769410246491303985005649020530858034510564221294375865941240917575359958770063518685540921292953468636019334409659908718448693451088183500047262150731098929628398858592091950015621909274349594511583184035161535225291649787922943951348041274276152823173679641214819099536585251943851913703339316551867259210283406249270817036134581320917210146997835588991705194419990322404635849289202347742578353076327081169703783302656052380327292960735674162409574912037839609348268282479175101357013285801365339224460639660091681901628333465987984071011334730821992534234255974389748322625224877602753680661367957452057034609694517943277912124755407173572339325342958336002949744627362789783358368284143879327980024723227948668129098718719866343541169430391569493607671844923275762329777316625769851796906805846156695444393245339763503919909208730812916934329272750323054165347677355569076316887606521883774931173513577666243173986892779999845461726432593479977044068669900723121335528988849807511454418042170622890177805436786540532495635302777074932174953364497442342145856502107915280384326313419500779866347912875229151947249007294653331743439661020066712072152123009849472592716903006462038326112532783109814773727937890239001352497793169875856733377863909469296676438762050502381277994432544661605914584689175241158462704533918844877503454527568496135642050061605096052223848820572302343458456195156841451897753302843166421318533188989135453419226290822232744169767458815003873513076654945589777747781731381296839947769300010724700740055494406561183586813715226766937317175763559500067665378532187757300773391095121462085489301724077124937001010169699144129150105701822671466589047011020883765377552374574155166034068212914510651870656475810544267626588848577495943191198368954015953797855029422136065459068102423802746734571548578058759975529891609390974255162209955774818326994523549885657944484608915599736722730822774134955322792550493740112524175022335017342429939826922880610447220028951724209457030012969761082886085945162734116425508969631217767995852376428729862908345475561931700380856717847785706820525949996563158414324583918365092248450403997527929354203594646317062279287349551847079609041213883028170615596357976229662856388860797960577961184778398712671471457899330901136627873365257320351604172647659733967527495630222386922152986288156723292660848187398500651685716495636314019195444696693343784509197975410680451584574087000598517354462781039763849410932779889412741291402492486526060632315553625803520)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3248480404210543035688134415360,180786690857339584945564070951157765121,22068687851214777970012093631697922,3248480403915305045320213468166,334986226650931673833344533357150344199,348928272010818129802198241841128772617,676029001627746631815709434142066837393923697142485348965937802340141985333300823087750526082785487538397988798960652,271182714529760371142984030935738749969,666200444933937892474274510473254680928855583906563601460623561202273531455403964088744387471861934152927562145305621,676029001627746631815709434142066837342047031360606679496675795555385568629473146328466757979354983323980834774553623,11585384217219684563760074393597722688971279561619480392543214743241853931526745895169713863015850449596149405069027546746684810161394712,41378651200962698327495732555650074,137187071003,354245183993966258135752028319805183005,289791500535351403848500148974770361375,2814898825899734948486219871193763530478624,34888101785837554388561591849423905,289791500574969112473386983034631885861,446104400660633770826765350,289791500535351403996074101564446774314,285803329829580036330057194135986017324,121319087369427989526499044688662689905019254314030,690804753951394561520547705914294963690394575106290988460067169452527000077820686612416780005917407903933748702450736,200727545634048443732645679314963469364,3644650234838908665820970751030,993845963730354090201080174089524756296421469681980471,24015403000916416018380011912565816,22068687852419423748623281525494848,24016086405474498940258565040116802,1101598098692527218811876144030529353169053120180229187,24015403015424706445376282910921796,30830530399283615249872344632398917,26936109645077081469344695127151690,27098388727737259745465289083917389,3644650234838872628229469377615,29856974723800044570455812294874192,29856974738307892383735677411693649,3288119872614595078127415235673,24989711416483701102559725712348251,354245183993957794326849152608494523488,180789044280397931634582743388680098914,24014897915335315691232747059418212,212692057483949362586764518720271717477,690804753951394561520314074179620692570828599368909891466418412366734130997612277067030875928367330903700474295325799,348267877318712142683245419468543038569,281815159004973679185611412434631169133,34401432944848993723449451261203566,4199393661761154389335370634352,180781498580257865239828013289903985778,9266305612142446978376200461185324459555733223872581533716597267897528002827219247319506938997596733415986294,965399710873574785583266361766242220891898926745795643442494861083326826184751440087173817782384858338431,7908554431476324643498118035589056273546436026003112377891846234621488094544052578639264246654422667980018820,162184233775764140360870569237741704328,212692057483891332376283350872844178570,2931567749135250637747737105548,291120890849837898483404235236615853197,271180037271499730046202059476307809422,204715715834672573900997489475398571151,29858074032691326201685171250828433,21073691127130013124255331346319177871585356561527175590204835435275339676010773640691682296167551697886083976653705683506323,4199373111202938668735928636564,334986226591490001536878406972133348502,40891873363221060489669272447751320,24014927624687332720740317417149594,29856974723800044570442618959860895,157130338079581116289985518898565199675111931024545,34888270128757788061640817137620133,4199373110760162767775937893544,24015403025097441311990608369849513,2896650335486922270927977336381814061733034,271180036964461581656322212317681587371,271180767418438420582623331999615292588,3644646608061341673967591003309,271180036964489387983389212711083316401,40891863459698680045124049199436979,24015492156780269859370401106793652,30830530399281401352353118770599094,34401264525766285696563237355787452,265862475835275876673440246468148991166,33103002145452433817909320525550784,34400779243598298606889139083416769,271180036954558061341822885191557485765,372204529363633854591404245344308794566,26611551471292030678585444024489159,354244615838900884223001227105633670346,4753998060147964961446329062604,38944752108732128964152934479205581,334986226650931677965631449019753174223,38944752137747086234360845190075601,5620277838513471104152997434859958932336874711,1287211732179710479923571814735222447685150040179250392,3248491284542811467755845096666,334986226650931677965757481639330190555,34401264547527393171484336630306012,334986145461851586929980538401551291613,829430722490879618731146630074117024725988491520840708419166803168,281816538129596146542946794053580526817,334986145461851586930250752176412169442,334986145461851586929980536201991165155,3383679019506195164679838232448158383390542095068301686511282872751334,3248491284690277327364642051306,42269383506330724898931301593289965,271182714648602611815201425556213863662,2177924133907869592566920800272141586535670,22068687892318255800852101250422007,271182714549567408672370972777689912569,54455112777958980424954,1426203646406363384273394832637,32291636405231357677767748917236990,23853123972658047252902510973785343,23853123972658047144816119916893440,36835133924361464179372770690438401,36835133924360283479665662222243074,3288105366537777359709937374467,25963385919706884966298264565880068,4199373111055454801342875604229,3644646608061449760358647895307,25963385923326578659207678086092044,3644632100508784434046025897229,29856974723800044120025480812860686,32453915507237153225034192329905423,5159845313771883211573554451729,5229169955971864506967905408274,5556111869978225804651614344467,5278660957928441062175480714516,5199490834480320189646515672341,5476883707463961467058070394134,5397684562711358952885683885335,5159816296010221388152397010200,5278658539781617894542712935705,4753998063689829893392087127323,40891863459698680045194426265113884,5051103673118555368540612793629,4753998063689829904389082453278,4199313872657059819408840693024,24502874146737336648951355551454497,2931508511032147689380639905058,24015403025097441167866622859056419,34401432944849288853340232105465124,265862475855098636879760462186579236133,3000315644748718280170608313967800657646767041804911077267891315474644554377596447507064799433798522093964186898152113595360745723176,379773929746248501161474026822939942950116098237948176380218271549887554656200204173683830782980006848608338897290257322270102825,978838179326641610846611015449652886560628799729203540651894795689109577411832405759459082742014501033258,951961242420507960319921708082831555223169053762387746233094926477544074957670474414888552822755215643947,27422946905149825990960749471700269,8762595218031459423623622881809710,8762981469831269181649889574098223,41945072953197184699051416328705328,42269591506855611425834572349281585,43567606300366547082898871844705586,3288206919405948228712668894515,26611363294734209913816903898600758,26611640600556564756721445286188344,42269383506331905562609613042521401,38944762041267400859782169448191290,5094257099272709412673368195142825986154407036588564755169389578328933288513454383785213161354108878472814892554530166081,135573312834,3644649025912530536666133599560,26936159162678652884555691091957069,271180036964489387983281088936362644820,3111301646271907387471415603318741062796899044939074023400514892588701133304491230524228252951108002282192902572468400972253685192021,43242770778445114142980012639425878,5457334272644284514407544210366721389686944510786680120897316254622108099915292936911084635046088291484193800498511451479,212692057483891333409246967007078290776,271180036964461581656322210144965104986,36997581365657911747542756737946972,4516266421989107466531910227293,180786690887057399443330880924664698206,38944762048520955777485337659217249,8043416634006635913586963279021901210768750690847003088231,2703710616775713404783830340969,24578497036351288285073496257539696243568461899783041302033237314340976385404865512011577956002559893384619561125152334765530468766029164,65887010150625506511631089732596156705984235308453672570164591,4714380351523042100796253967728,4595523598870706588606110537073,36997413005813306931700094663300466,34401264526974473574346326309705076,1481004571746467187767210688394810408146293,34400759436557670040780546878182774,3288119873500074831258585699704,350923493198474048044319940170211464570,271179955834848555524960163888471217531,379787894593939315741295430354529127529152488139668812078287141059315264725005400978300279021409537344621873678268539214097388924,24015403004543193477223899436586366,957917872726771166196340265089409001712146944822089088,29856974723799896546138862640338306,271180036964486970131641859677476361603,334986226650931673685770582966497187204,334986145461866095072833575474259826054,212692057454238801643807279340403561863,38944752137747086342447234636354952,334986145461851585602031137876040488329,334986145461851585159093107324897465738,34401432877147967107293308478723467,102284039564,334986145461851586930196708980883723663,43243523518530599723453031593022864,33103358707245695955364507380618645,40891873363220765341770689896256919,348928596598719402675954264545849152921,38944762012251852897356972601283994,315971628572131556474181719606844038374655247240072655257643095458,138253991913213185178547718289151759780,3000201244716435133291228868617944315687058243544548007952109954706633332204334915607392346155650084285830299795530421102378106328486,16458891953818143569227199245614054489710499245,573830048055848456828088988617028988568901527752077918103998886637806081380025258505524162847949522833427151108281774,446097317110909466358945200,24760944247563826144474558986460124771020033268407793432979903772184254283681622055743296521193766059195225882234474466988061141269321138,19960139378827648578792758921860533,40288013329350044784054,174183358352892722065350742574404144653038914165602105024810533672152028783121966068882342575196344289535063691029998636372034353571318306231,281815159004983350592168292084633474488,2297891170954439507351533884861,34401264525765547826800286557705662,676029001627746631815943065876741108513489672879866445959586559425934854413509232633136430160335564538631263206086080,29938936276057447151195980998284739,2297891166231496493352251135428,45600675622578395649480,134831242885678234715287371766528706132179909973455,366249468353115024434760220524778284944695108119782811607509890003373773792998296634800425171709153485968401397900133500325041616,366249468353115024434760220524778284944695108059074408725455856537140589204763330802225211451329793446849263593559374587662276050,850780496270947030184693009000118460968403774504092543313112045013,30912491999896868960610888929023448,341258444614200906684619427034428554374291904668997081,271180037251692689122488069902327092698,3773394791769710010273758746075,3044678359854651317923862940914089996901750035508247378880405630919860743449258257718852832285345005679117613272818268105247832511965,172635677713455227234377929211894527935181803888307562025128032282095744860557219119102292136291006952129126050283558475994863070,334986145461851586930250752179633395167,21262616986437099861468381458335589635347266129031898184220105359012109516473630587148260565666023633445420310647795798297771307308258786,107677697782156332955455546982673157297491663838976164132885988,6253327187192918187392822432251633452963176810426621335015,29938094473203659080596152629401065,1414231471828746273086999965950646787480546634448416265316630773469641173834798834519245612694257807511925316481941647832572248561130,47371563053654512604651,14117824871366348321472746102396396,5239117005438442422299541378541,370207522650437814187655836135850776046,334986226650931677965469249056102159855,204715715923834481203200828100095645168,285803330275239659693887766500092614129,1685199085051895914015898220603048354278323534860921597487499572254197,114098476534,61480129946108494294676346887687808463134431308642571270415532274015148810510868782323498820819177736055042446842,374189365104777905589210038617256006048644514963363323,33103031854804450847416890883315196,11374719524950642685342765600684489348327609855]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 797845992913080540627404650077078996528924983355864379057731312581220168658668611647427608671177714328511675692188668793832633961237444434981537167590249495058763240424726900999318128747098640918697063515386960473855008854479477698689583777544323127834427821308440762295216697675007850729016982373468863312796282399117364941446540203533083597444285856690972446847774022379239093257271784177842697142555487185547184329615318215963706336990246882529059582995304548430254162454514777769435799970467333877057256301780979893471902164495214770007556789158054484533614200927166850975469705597503135461053355563355444416394547043146338290594575515988270410363906746638528453840979194191340835614070642642679588914984898283381716035518633237753501640383379870116517007524930735955495581187089270760733761455738378231240415553121275858777348791140318181853216796216134841904779490965388284684012003977110307585537833062602149134431139719855816280689114447852078812936448057029171744422996747823132047353906017564146192477437684314679471285716277688517284470645934232941574824915105406166054141821189883942704480928882174297407550805859558608543956848572777402603752268321076095438211136368351838791098010412023212410742617712006214860535911745790613671680293705021035679235618126715643688711098676783267083977297067127293017109991328920603209129095397071043687788720256384160098341516700808165526125854400158133797292379790530593388051729657732342204984688694919343122047117172191623575031793767110744039539951132617330981399528739654747280543799287257795998611007085883836617901385525325819894626178700740111542779762926822298702870800472924309804593821281458731590449399592891423385269042977294901540560794196368234922109062714139772771619608475096646637350025579966563979395969558309263175199208548969921825246227252438689616930703585245902482851866589801373861855139221515689150444566346583307684960438158584042472532424903022777148586537988552390869005361235791220051862982453144274929774018087461738822906146676120639479710146442601645325625981090813099355375947340835907825521180187529285987721153100798526424105590602024326123466757834593169025877495633348146457441455744843655210738450218802934094807308042262943148893672745444637290936297711734199948233024868967407449124206280492944810067266759680781341776683136289721597446381786567444870162041729821764183025272431991388934304401215710638812158641549875017841828337813897747103977353689240352489922027662491443661061917547885750837145722560491824919506195771751112273413476919411710038686830749554990492292042137230463404209444046290305815294560551781982572902565397778831985393179027629981304324002189191668731870666012378441622989569843033574815714572247893687934702498656301813969918076710007265053062570889957199010746237879957124898156092867173319473003384661340334763986282146715850552828972404993362413916950230426975502574659986384903896059540218976064492095105808348712832388023779929119373464959745780343657923791292043186369377826316261530671249292708738564544734487667106654262607874263260646254930690221418593658018073154016060307215724830754754631492471900682135360178422508913049722005986016465577673453256302851181469217456467757792096151989064746066906596644207131879743503359299732181963974519314872191251597511126265316640777382691051011866702505646182761886280220584651669586837452122532683602969129844257178756541701199790535071794411767632063641170097290142782059343541332029084726257207554433761222033413224247668600939114718428102861341118417504852247907753549921632552134352059317304838745191047664369776398473585418586992420089026194343744244889212982216705618122788937924831679930629403512180361779006759589322704597409462348893595568646750303171066688253362441651629302042336024909997532649134380765155939972229241929459514968487337194720688897289153283492017335418149226428439195257090894705127275699832734795812486133142704851721011442487235197586627815985499527517267486553804952743493448467503486896084697582101548697333462602478529818160642936638)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2248360270018290800717692245506,343615416796830301749632404772587116035,523346227616718024868862399298106077090142568404609488545211148367788356955334461858008705190056116460279284963055110,2167055037397761481102588292872912767129096,93181836414231628294315927382242873002921398015501,3773395998924552176818978297358,29938936276057447151195979118974479,6471012543075191926500488300296084521006321201795088732804425400653330,374382192041153156604441027591264954758564035221827848960857658922103375752171955673157829861415695703097360428398727581120173588,343615416985061271416071563395457947157,13631047040878708231298012071335449,2009110840776696811857920514226550019823134,2177945404152109054947954840167721465910815,3773497558581160744200061097505,330042799611146500409759268,2703769857682865580741826778662,25111423198109535113332885581654124277511383157483258131879473,138253748573827632040485981406441772596,2416733410593332912086616512053,2248356640289046589891889731126,446118420186129790085994039,4199311454657918706149969073720,25963385919706884966285067473131065,2009142084206316353665429595411869469873723,3248457433439234608620227499580,3248491284247627533779473307197,29856974723800044570442618154554942,16458891953818143886143477998843851591206934079,40891863459697646595110361531946560,46359122283477600239437747414909661004652844023187033249538363225902776008075509141867837676184578333686334227402291094328897,44708187054823611381196315982028599235915228847937513815291779071545724651938358838313724950822674325768185777039726119851586,1101598098692527218811876144030529353151034323624236612,981862382080888173045283603396228175142669761260918341,413046755310814839438456815484394333870361783832884797891529512518,1077386947982464996111138475794664434797981201607528120187494316131516419743759487356217692445965214127687,916125326545663092951002631593736446773222725806633353674695100862123405018787899288794512930409501791816,2060145019191591904061881325129,371650874001753927430048649822775149979931641927574993667223206710874353658864458483497101549610507662256181179646600570395006538,350926333013140101358080030046031255115,18824175867664487706209633519146579,1023782637246374174374468139226923248000974142375564886,2874788522477691342063081152862347763979864,1263277701442455108068966326880870704354907,271180767438244250514482370692709619292,244588093548420867688758888981250676319,172635677713457689859765208346881659161587109974336889876367495256866348604122232922235530412881849470794836343646249234798319216,166625995613806476520009960188121252878059236103793,43243335325048703648575686997055093,227315350190570389196951915093632980599,1069699889406013868998261839482,3773282345876217279078954276475,366248146241177443937562350290333352065603542890702565406524754911447024518495825302007388168999916074788717099334939370537981565,22392612181561399754918322407315070,2911754666534079754208972740223,2853009120549484081333202616233846848755328,45698066314687351640454475133373317813698718100419325070777796563053523366898681238927513748432676729737545927948556776347266,271180037271498519054347108594079241859,11770583520216274019855775431572852430914105835360180901509,33103031856013376667005104130004617,285804709479109633116561196507926566538,204710522983212065327464236343005189772,40891863459698680045194425459807886,26611551471291883068604057329112719,3288099321908715335158465959569,2744207168237624750332708784905673481066132,3307908780684068553995091121816,354246563187936337726579457820912326297,3248459852176353591022632310427,271179793743935201531046476143653557917,40891863459697646811283146866955936,281816538674303064078691374547804264099,4753999269073784576075235333798,3387302585072822131430645241513,27423036036831769076487460338374315,1414231471828574775849618456249722007931064399611752977605372893462140372500774430678803808421455057703450711902495101617931248834222,3248480404210452950499029423792,2221528798401520984850725632367132471465649,134470283023916752339606839867814281903061489424053,157130338433474777887761520900474791404150870939319,334986145461851586930232706987282142904,334986226650931673685770576361911228091,265859879706664532434231938141869577919,175401428183101427229613827673078337083423846733507,690804753951394561520314074179620692518951933587031221997156405581977714293784600307747107824936826689283320270919365,289791500535351403258168309819045746376,26611551471292030678585439728965321,12506642325757639942623830882224865373055101343640457778891,26611640619901001400292555427681997,3288206918668078470170923112142,271180036964486970131713954655714940625,334986226650931676047007867593627014867,271180767418438420582623332003373389524,3307912409379988781548408608470,26936258217225494326579274665301720,343615579333458902830439810956124034777,592299738460408363490317430235410789751210186177872784036048247635431116768069465006363158802049460129269936038188771,2814902813746090523622507485805807757530909,41945241321511058780127383565473580,252563705030939839641123597313348867885,11107034378591728606936492443453446292455036727,3111307047677556026373358267515736508816426698957356681710938500374992478278998958596242460905178182832614848146795519319104909580129,271180036964461582246708094695778293604,1655299685651887890159782656728240904864029639753340777,379773929746248501161474042501700251281711822434749457282980689783702819449721339208677181351459428762116648914075214022747199338,24760944247563826144486871361238961533415593482736349532787388738033213894772063849909670670821202115666724877954246527124064656592836460,43242859928264339102089824987944815,204715715834672573900997509266607871856,24941916398499091730348158161446959977192260374006638083725711720770011078784241336354709468939617470549812983745445091353029489457207154,26936109645076196025629157068281716,10348721929557946407712505632402277769360349049,353595011656118440685056017081438377850,3288098111949878052395382511485,46359122283477600239437747414909661004652844023187033249538363226304510519140256710753328199269868984316884975847989303154558,26611640622318853075550610796058495,38332820853847829980366157483838912606833108508892809601706561045309159932177913589247410687848054055149552899969,3367464108536527704703445374852,289791906470745565996116862691509180295,38332820853847829980366157483838912606833108508892809601706561045309159932177913589247410687847891905769073907593,38332820853847829980366157483838912606833108508892809601706546072224796252318650987063671704704142156481628837770,4679299420635721433150165708476429761576307191026954297083318612332128443451480927825097487319134786572883851,38332820853847829980366157483838912606833108508892809601706558052153806678488737108199913324189260538077362886540,4679299420635721433150165708476429761576307191026954297083320440101215812033436687726867119434127342326355853,38332820853847829980366157483838912606833108508892809601706561045309159932177913589247410687848054055149552899982,314022468434721423199159562107608372075176824904849896257180025423665530542117126178174825018134232409020618166605711,314022468434721423199159562107608372075176824904849896257180025423665530542128015213916295046547208757229176131524496,38332820853847829980366157483838912606833108508892809601706561045309159932177913345858495442404497311121014888337,4679299420635721433150165708476429761576307191026954297083318612332128448769366545858734919379366377443923858,314022468434721423199159562107608372075176824904849896257180025423665530542133459067173032169504686299044554282735507,38332820853847829980366157483838912606833108508892809601706561045309159932183231231476529081459907049992929515412,314022468434721423199159562107608372075176824904849896257180148083172638164401468123358216887801785254283085049075605,26444811223671361195975459836443627120920227167123583399723924766718165310010392615207083554721429686643372841838924431202198,314022468434721423199159562107608372075176824904849896257180123563243984310179734389805782482856175556059235023427479,314022468434721423199159562107608372075176824904849896257180148083172638164423252177016204804300434948806968283862936,314022468434721423199159562107608372075176824904849896257180148083172638164401466129516223210427975898572495433865113,72302214167530317808782920857271427480494587892784745854150328588087623844940140409430186394021003954179769735066,2221528797427796945896215346076442461738908,354246563187936337726579473214343550878,212692057483963869696599878874252482463,4199393669582826097960979568545,3644632099622890358545768159140,32291161032627871301385623163082661,334986226650931677965757479436548839334,29856974723795764439373782738966440,21073691127130012867358843967779043606854439318491384628350706365494768326645237478640627797681024094731320328265791162128300,25487045441720796898260150866707621809124905476493510449518297271816610274849972978373831815343945046418158068650074076939026537629456311,46360826976799232878591789027057945813995915768818877326314348637720674356410746403895263749879221262632599620094716834584508,29856945013238510939116907483535293,40891863459700450932625502382069694,6253327184633416716419899813835382101318240454731215935429,271180036964486971459933571157525796806,21696115886713367581569410883856090192613504910596813965334475,980516218044207988565208045516,26936278030309866492907713909135310,126832543344393018565810344313563845577419336858002877465782292417925172458130494336374740,4679299420635721433150165708476429761576307191026954297083318612332128448769366575569295862228492971801679830,22403290615650938697751376400588073774665520732373698022254433941564651462628640659418,7185003521376989461186718621927837405915550665658286826965435458623451,2836665594076476919560613180213664640538590,265862475855098635551324653110103119840,181446518226377461109133404569010804707,30039837904208429702569915199145329259237187923854087493459298350409193444,4199313872509557935408318420965,3044667529113658658489765345496412135923002167250452090203722160604964400920920680017099280742472629018658321816862886328762152097766,2572472061417237930206949627236227767527509345889216490750792577219012310106166196607534214149371744324197333893386442727,898207368608240659266543093349188892548249561828756157395495188054413070049346611725747492984236644866024,7358114763638707480711521020716563549938701608253271425415722386179205810740678639466507791819915730817751017,1069691426925276478632840239082,361878441348591656569440803303341538556328099929561182943785186314883930003435,246086352111275456123943170829816156832456299233440340977794708348246857881580,361878441348591656569440803306630229510643113660334947513197215383571646650349,447628466847664560415892529474874276805478154478138880956010076142,447628466847664560415892529474874276805478154478138885357546248175,447628466847664560415892529474874276805478154478138885357547034608,3763492480380742175149576853489,447628466847664560415892529474874276805478154478283040128041261042,5159836853800137316764074809331,4974529813772874108968341833178622163261878545978131478109769112328180,246086352111275456123452745311398537291671708248509468115268313505403544803317,361878441348591656569440812282807598306506593631530764321800071643116891281398,246086352111275456123452745311398537291671708248509468115268313465821126203383,361878441348591651547587736579842237144988648719446636121132935656256135763960,2964508191527662850616859109739748057963649935593448424050697573186970673771714553,361878441348591651547587736579842237144988648719446636121132935656256135763962,40891863459700450932555125316392955,289791906470745566143690815281185593340,447628466847664560415892529474874276805478154478138880958426552317,361878441348591656569440803306630229510647765958320194718752378708282627856382,30039837904208429702569915199145329259237187923854087493513350342030661631]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 31276163011754368304306186760584110979035629142528725479978058162760145194331576485613526804014844984035036375322831163042772885236554181253363789212114392468375502478438510046904531494262289383795451835261375868350670794568662965994603223232557279659204086239188167251540752441572873018772858519667691641470055177966142425305036446515977152623717419287329247879793359337303516479661112009616990020601270133951936396852441889153756334427752757263698954419265116916549529167496028324602765553241508766552457956818022657531402121695302621521144008955112711371393990939401124375466828840574430094878356433332547926137455489055386945393124159415633062818171006393949168472940621110758428872989841799596954915717881800267851155974372488823752469604642052442318150640060916423087613776579277089623958352419755519271976593564340607405623887961860137972371574178808904674314755119715013057287749787544785088943989511000121373458215058858262546639578514178572957382335162370304334850759723510975842450017061927469909711271559351161379839174313460440568421873383081537766823821297256869876325130969950970928412228013441044213398309656488162319646129122303359873692582505251907978769753118399424091160219295463776100355785099123873481181931508845101432572142508206235754497377361751871389561306545757072663985012555356555072433439212111148358631661964399963714294958140006658764813695227609167664820899871886736960219026573204776723118715147241231745190354621212597877077754758709682719519660185369878756785591110974759172092293092142463806309851175162535953644383988451981636654171020721124487313890752106345105982205818166598089093832244187347715745821962549630086653033160667011720001769962275408013824794484570224433338207258320689781095285319146117737630789091235986328823263599031524691716567766287733072974456041507783671999126831668725784669825334475508026027548901698645188786578872868281066301463013324478800121655268866062435691082919890478655190719259447290980504337203198795427628278038674137417648194595241330725276166306402707587837656826863719003122434602835675168485012607740829459675701775330773196853513811604864096962301760805106436959643432008692745553489793964269408660718025685368991841020745103370269089803282150655817934038530246492677296926947309284919225109969605963540335558518489497673130922079093901230121154916071117139061051865118425531461883956761736642591657645573162841943883649735342835093181454548987455506817806180949038305675062448284134538077228151253345610117434728677483067213381129684451677074852047690322911835478039326290730893058065242909475779451844303761304298412576730821448112626862733372564214647661256529975324325563823464409209202949408207155158441203669794604515710334660399215064292246276567726194722380994645166563872912654988522770085790861077317821942293833231616874499052059022209469085125837738107703990305911438527161728619166887876475904961469837286898561585154528722899357570803677291091167674116860701660009169925861110334420002260812170566823365910836746374198192140461970704043359573887279550027783399820554343042736850818517736506458425951782934574605628457725897403410332128274845832473926323418058043103253024910356691626744608575842964019230976033622967434316442101311602429348103495756280256778225306807545219945869449462851233862617271367889351228112791399298592415263861520836948783396658520289404171831693818695293323890232184777590299549593799397091334389870344514552246850333221419146841935976795050500426116136365348541651955105648957355536135382461384912239688768274308030505048514725912728377497937581325958651817325258283401745514327456018027817108216724531449167642125032172444147780562679168453578706298831923291510227526267167124983083342803792635353406253334842285192110825127509280101008105781808889926164272968189123801478249393866821050)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [15482488201219850899146770546089336618337321393799179378147252490799120832313652516865,5659072544369824247978240651234089478107036623924198394719036671796542567626944647775759289403064502520308640338692642818,3228126370077070458493098124565872451284207417861765551724111909999776038819628004786020941708740374320950348649483835395,33103031852387927499872723498964997,172635677713449069317580377960171143546272509718231564649093370783952682042913373974150908613263808844201202008510658219545303046,5659072544369824247978240651234089478107036623924198394719037073531053632374513533266282374693715133071057086036901468167,51227256296526451642638364009403919860683008848158537351174156,2964508191527662809477638189613504796001454979351000944447499013684800893233928205,40641149462303255648494769508688584034107720352771148430580896517461383184,379773929746248501161602462745435386979210736349072572369274287742387474177960630762868175993204190402764895507181358099327981585,3022576202095193621151078300177462449850436638920872338940005880739925045809570483652044559530111738579068206151098757688361092225043,2009098880077712182611919666799948358326296,197679515819065162477264950740364126021222640588828,34401432943640362997688000956504093,212692057483963869696599867879135680544,40751348234427384700713556916924217638408665972235058131586897360103512100,22403290615650938697784288300005691299631776302077050018666260812728041056276962187302,281816538684193284142797183596667246631,42269779647145509667787327188375594,3666972400416068078926991601458170075590477041484913766863417324574765,30830530399283614961624373072926766,4852200724706709028252535048931661956259518640884593227339806883450156696715591567874024497479389209653537506508243310816,719027789234016323418597694428071647433396025829456744038616252380649748804933689271538937056567821965563,41731730501945860046758662045485023174430769205055088614235404896324711142893848980071935850263203100375452110587822340151549,93181836479570497475268013209216162269107357227263,366247485185208653688963380457067381872127046087114774523680191676987086953011970513201468628333686727988159618518801675066644737,898207368608240659266543093349188892548249561426997108442430760763796180568173447938073200392217959700744,493794722969422167373797876584562430347387193770160740073234237714596463322606914088485216737460781203663105403492620,38332820853847829980366157483838912606833108508892809601706561045309159932177913345858495442404497311118598969613,26936109645076196025618161952004366,30830500677841897014108343892351247,5890275649405061721445151766312431706194782610309970513425844282929704661925366961337212079515768698873944568,172635677713457689558968228583792403501318033774494562502457851513403193727381807986402174994246215065494070233116930757636495871]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 91688595344792899698814908015896524168425209030191895492791271219245314850018575035985112271141239737159325912152865105345414563889064060411813773990036952651396049640946873237014137826595714219009423706773597744036375947667128309868510868788267463538515861823732849004296404010374222404655412914310985622455765757989413826126341116130364567764914841217650710720966446269061579161750568975697433887336644892117529699930067375932698680178038931791182543752760152459752737771636189213603252174685694795722622215446060708927288350955998348803356426038796114138538722953565698510170658643627105329004070189419121456994557419273053439312110090854210920947767209945007073636621136560481708490683702069272834398111243277288761127458326356556882985541889307439427319562962613797084689065769307361770122022903082090022167027382356618420586129740242820742602631944449726466524745670063690585811095822096543827551221696891766235768017340357744381948775360701648547809391449916980830472546647165703579681267465317515987162900924173167865979158337624207201336556012298083486154657925751332447326852369796281649158819189820618241470583251780062460419239301629436936841387831699479758765134370290860547199869795034702728951791651962462943115037904401867956359750580598476441272353768005271411195273909625393001692599989237360925583378612125511818760315986101185736089226180777671432790272804391505573624855870924989096477540048391342488732422743450449756464308070073446792105376553458529930707234492228183073632293404570393232106817112753318278942792987300188075913230548482090653602865611067384177681931609569018463888250339896372087332492071835993964038763781690950836795646310931758683530123072021899989498269624168647794574788014169618342292159419038184786851620740544555071769389341283575781165211450811548241647789623672285349261122114081064559759245114394838669998383080223731315530820836778175981091317824576561776527819155223221139983349203291347260764660702759808008906099471967285584850254981133271400975416191228089716374010630263887141776101468991712604921403329562215542226005059686920348772128127667405337211216051767410429116833975209202885775390335011565152162326961599542727698234555935744093721613412766994650905341812152243257511768988658995529429074397257793871870645627523764267384494945305757250712827164936134424789962774343261893956145354263463875228076163080282928379188932312123750989868631875839815051394360752101536037555814404393853298127621830692986352374620989155735964406506005540324037863291610463834120744075344231736704231003047855208586303230564146552257867450187750935183353235629602675236303303460464296516505921558992471219353607832663169984253460224605920937803449757390151987622791573027895241484993619417882257859020644452960307823305984967972699642091009025831407282777418721170068589060831884965632212018798923579342376880358022061922553081034179886158271905462878246791064208124425405236713632063254)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [27098388731363889594327795281140322,34401264526974473646414918148332137,7908554431476324643498118035603889422648961221896108008904113906062830613962166441074734184304929925442411123,314022468434721423199159562107608372075176824904849896257180148083172638164401468123277087249387178446464516781873785,157130338400843564443795387540773098955725361027789,46362128188651862609873295330078212956698214722128545177225110962162056167126528327778495094608022582086721618177468726876913,523346227616718024868862484857595729812358064668717151618929401436162926367479768961510415039216180266452445837761287,2800569026739736480639810414840786751799248545522499297440497472459956642806734283571242056423548435830489625156035551252416093592329,503645224518520785261921847438937161881010552581559820314953217895539840507075459103235538036272692975109013109840652,1480962036369759653480730837909009407908621,42269591506856349295597520731347726,27098388713229707026021020586580752,333836922092354803049215800135557254687514114856840792607492311733756663798550,54458607832977480522522,1547566552886789984122624870470093267973629355485371165,523346227616718024868862399297608632436935159837828368289577333498782259223241256252451196102240104147910899303291680,35122633421438936048713265686975428061175515652573925069845272116590657132432089558586516331833278920033793623467584525540130,44174614422435504952324317905616161899990382200793008765116760868526660471,36665756832581306436978679590711146373297222077351788403636435744110779263,2964508191527662809477838738068057936483155562236722654941912062709783156501257089,94907467507465010367350399642009515686811967066648154657839871980625454010469017765264638587559356351209977919821269928876417695999810706307,30831689114788491701978873265036164,12359480894966119806932607741258271276365461969278984919942,314022468434725911711353571370065085296551100418474627598908722325210652435360645263977122173502087095681426300967815,4714342874379803979978128137096,2572472061417274668739408456663573178749346614627812838500729719112257302462938584091990640894597979156151355464027839369,2572472061417274668739408456663573178749346614627812838500729718989624731561733797798484247586682498422005682455472872330,2572472061417274668739408456663573178749346614627812838500729719112257299539890697048093302370618665535371621078489209739,314022468434725911711353571370065085296551100418474627598908722325210652435360645263814823278962182684009968775043980,571203542558079628563707176672442229203718125824587667716143384086712806905606628416614288463882755349389,5215248346573636838615266868905577639415210203025061231580679824771566707982976776809140088207504794034114390775319075726,5255596000918744785328640605968124699951611856038017848968658877217514327076989920475228296852506947650300377837393255311,5406899704712899585503792119952676176963118054836605164173580323889817898679539209223059079271265023710997829320171428752,5366552050367791638790418382890129116426716401823648546785601271443870279585526065556970870626262870094811842258097249169,5336291309608960678755388080093218821024415162063931083744616982109409565265016207807404714142511254882672351961541614482,5295943655263852732042014343030671760488013509050974466356637929663461946171003064141316505497509101266486364899467434899,636626995431352153151277693958200395436427026736457669870688455169312117344717495555346226531852176920020280070478740,314022468434725911711353571370065085296551100418474630890319645059430649497396889450580214086330474762342750096563093,38332820853848377894452340255134898107489148000297141648839856969002743096616658303309235237919490273091854113686,2572472061417274668739408456663573178749346614627812838500729719112257302097786187657097640854159096667919749145625205655,2572472061417274668739408456663573178749346614627812838500729718989621740233302203155027916311357154828686722101097372568,38332820853848377894452340255134898107489148000302078564319912393214190971113360017515896667131589306479609486233,2572472061417274668739408456663573178749346614627812838500729719063220442329668284586272599554987095752815804100252900250,2572472061417274668739408456663573178749346614627812838500729719112257302097786182211250217525546715686244127537744681883,2572472061417274668739408456663573178749346614627812838500729719112257301366812356093813452241830724889676916073961724828,5376638963954068625468761817155765881560816815076887701132596034530795341663978298253749690305746073753469572462325898141,5376638963954068625468761817155765881560816815076887701132596034530795341663978341823185260662272215254219860013725359006,38332820853848377894452340255134898107489148000302078564319912393214190971113360017515893037697673195396865825695,38332820853848377894452340255134898107489148000302078564319912393214190971113360017486182478820985525635800734624,38332820853848377894452340255134898107489148000302078564319912393214190971113360017575332297750670600891927731105,249128116522294090354334462590682164472097708138263054182343760632839819669346535044835472955169588686950571466667169656407694242,314022468434725911711353571370065085296551100418474627598908722325210652435360645263246836581898159553608991027338147,38332820853848377894452340255134898107489148000297141648839856967175330788506804555839262768105492941873652800420,38332820853848377894452340255134898107489148000297141648839856967175241585526010433346696623166330967979024554917,172635677713451532995078013558685626206737592049918302396399434614080657594019043844934026018211985962346708630582438715208080294,314022468434725911711353571370065085296551100418474627598908722325210652435360645263814714335403022292087260953287591,38332820853848377894452340255134898107489148000297141648839856967175241585526010433346696625232402348427628878760,24296379325103053286151626978660999286872621445551962621549343956053402425726509119688011975877375669913258663629801413254057,571203542558079628563707176672442229203718125824587667716143384086712806905606621161435823110440643304362,2572472061417274668739408456663573178749346614628144149290260253288140637834838129419899670354599722384875181953358338987,172635677713451532995078013558685626206737592049918302396399434617371868066321552075413464150462089530630693414414520372435196844,38332820853848377894452340255134898107489148000297141648839856967175330821175241332842946176510038270679598603182,2572472061417274668739408456663573178749346614627812838500729719038697516501598931788622713101859416452389622288329317295,175401428183083481921464366653289968014589962918832,314022468434725911711353571370065085296551100418434184387296108290070471447450996383932251385628059771839664237943729,2572472061417274668739408456663573178749346614627812838500729719112257302097563174759264911294131358503643746911274507186,2572472061417274668739408456663573178749346614627812838500729719112257302097563174759264911323866100619252341503542008755,79967857157704109531498229248674647754828876284117229980015773645331225157237048125643320903401438819550666791860,5295943655263852732042014343030671760488013509050974466356637929638900103475952054491008843372267906988812203363332627381,2572472061417274668739408456663573178749346614627812838500729719087737373809396578236883940463235453201279867644228508598,636626995431352153151277693958200395436427026736457669870688455169313214407696580771169647550613867517334835119102903,172635677713451532995078013558685626206737592049918302396399434612431135642532367241812603290924778397168519631093923600606010296,21073691127130314086313234076987991480314647467031042772997979506280146130171803860223956670740556965984969022076919667071929,38332820853848377894452340255134898107489148000302078564319912393214190971113360017575323833646547762407226317754,38332820853848377894452340255134898107489148000302078564319912393214190971113360017575317789017197483284173527995,55467860934207481298155167662968283892483313677941791520537783934988214756415118630251267200039312782987265940412,39748562595575114249918596248493121057002919356760449410367777733140922559363354141274942560990850914021125275369141128240064,493794873349543904748265779703388103870841463616599162688990315026780951476160021816059833486429396843194614489914366,102285089791]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3593199041224753329100398432279448219772263429800474639463666708955693130977249041224003086850925358163865678001832760848820775959771636436090369064576632391360079477647508794790390216748311219072562159677065936606169164262127219216700053927637843154001724475190133800764185090633740410227794398352230617885223078138881405207220495598575535169455428865321145320677011732606475603242420024911003868760904223353550950972940995358210559744915847846440541828842496421735260483511564106385175562052116028761437469787421863988351673154642602949577418948114505710587335262451902267048593223693184098619802314906499647466467147461469006031542382253877037176520440138762236702442648156172950371922089437853999003937223226680800661403203986839240727117947786490444739969374510540350944545654318394130523557888843900406326453796546365362368395756933390182864039261354777138309833336627716956116663565832886354122782113706964469289370330157721140480827705075207456839402181055676262118538830922227544474246505394900634864285895559566518732059315600604309376387243859826721796373649597123578425071764961640302045214157403782001647135973244253137747113399689858772717515368847616540501260768175856489342649874421309623233191885603500409935911007475365517056589828336295309148617532372366450501016490928921066908521832763939377734064632365999201991209104918143123453047104156012803848409860196415118464329717159861576619369447650280107568281597349560654879797882142958558010276424574023204655714182544125882353648348167134662591544389307982167952557427772485972788594785740959956212542616633585950347328763995606979292019867090297465286318436184174392754661700855173493295664615993448810867160059201624871685880373129740700796986598399844561385364794344209935760167601096565994537829035765818454753848303433181642180988292321147421733026272994759722209190434404385930218373818354832124119825903887042591643852926324422178781077102979352966211560516328201792568741171394721994497268806200558750654899737003797878407646110302540505622317236921939289351625407159513669418638079780250757794604505349405503239096747100107431021972251963525243291416719441150969671320008574219266215899459085818738045847654134508138644417416610521275143908763664072958611353046809604866342634737226482741783906491337191862844056978490065434430280001273932997694229130233418947570800830524340404629118873287406359047754428951621057282358392994051194133145550826117809808564776317754001955550958212189541430770279133181784516808067774419863108891528233232735139511738540447937142883253021341291922888187924415660909516261020176614166492625725178604850972257265893416893081080263445784691512060317553415494104465774005966096947691804555165679616694130133975529360054620049544904508695377255489512339547051001462307650772729401064982888702882900220713140598776352590919969025735811256183340520654016873190393379356680061527339500390470780563934437169405644450368035401429285121180269978872328664721720894865531219802051514728008010395438409676281475706502567363919905194501643374078922618621403108338949297093146639224871498060063818915116299130018960207888646372)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [7358117004477141868297245796008581642708312686885047085162723055394764897892224127843338748079472957441809657,225435870600851580567897817950787650404647684300823215283181947810205115890736828265221579276210077165177463565665838592033922318,60277694500676746185091037562662977910323294194247738976412357207135132964877827895182376135611923212063847062947,2009098880077761702631933017050561378360744,60277694500676746185111407920665645677930175879760257345174892250575263928234060429933884006739477972766886567349,60277676143728291682086572849424799643070657049214302878611656829339577728010713035805515733840140056771552189888,271466519819654171010117584679725563449979159184992045144410612722752540166818940762216135342208369071281625641532080847331630534,493794873349543904748265779713334568599037196459679844409830896502350952675728318391247847591644098848755025868594683,1301324851839752665706659648157661085048319]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 7954866950563113028705351351688116516645103596015509927958086265142106232922224303865277416319220565859996823720272572585176970189796188390600165231022662563958655793255517892744816266014579652205771306195437223017721616558422997611268640112847827296976097224605353755184785950178590237216546796663314044484281474435617871259075205843273946922762364512782583368753463736210441852929131143579711600262335459438185052805015505371746623304402078512593861799791573629786402984625656955916685858212876607368916190826473820403420114953003939839079770770261749963666928241986240781689376828260877738295349673677155655210791992392591635619255915551473079160412702471288152777402661925930508608970679948997991650556747067148349459025324691344743909794920628009720580746069889004636408051434646531142111898004116727790846042518095773171257192461885553356896178979290604584312585314545110393902363553441971642513330979360041465153433054799311805610081895361854661720189027270593086929015664427628027668513331243965474073803725338527733590620132944019946180752528899441500637939293130337551387141566321519108669321080020526351193002502877690685017171781396994130335130426394977761106943574202319310914703171472405242777776858499321926704349904510773929848656982163020032064471948038852615237332948248080473810892819903521812806147730876221894267028880322401526935368315005897575691368513669692357811465987787472205164148066519193181558489513664103928426065773056755784928316389953374635936766398775546250291509005650993792910491500968582465232940392898515864917588899674769748608591376699310709139626694009775670642924770804122733750703956037599867649977504379849215821010823627782690465325824979816739786930837931088027838129053114929951156062573118087617289575634415977374116515195761607548002273091522020013124930233520953993350380862437351564795806377923238708138433267746261217878075996432415296428199357901700057085618850677309385177400295550069703384584019521278440920222570774097765439676328116078335553133471441558719885983207549735366149349630007499525431923404582729467161326775203449931682585135816230605219766523187386123038783178926935953269607796998660935963497860406885343147565257809272298503344663345618927454403856288299646871460828924754219080298779745053434752425579949793920323357850461092273607035109898828297567666796423671238462088008529995335579120962034472825301942691613956105101723849592144525824718993001178086741329609215899551373461473949915876326937671282870698150632832118151202413038746380771148509830761696179095529329546168083089967942453068871359082724844983613115991681230570299452334418107786460061745344741666668438351107464530866107576303518601176677853409368075051811686357695512467997599712634960527700308382652032350281209538169112403786014007100873)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [285799435537612702230394084892914163465,109644454175810627473534302999165167634257438829208469876913743319173683215659333331830503249186758410,314022468434721423199159562107608372075176824904849896257180148083172638164401468123277087249387178572587296580804363,38332820853847829980366157483838912606833108508892809601706561045309159932177913589326643686508156559648077487886,330047522103732358644604688,374358559249918785691318929513987451819298198389063962192400207545918287804762012953905488332033002167485234068038993764579122962,6471170542245556477278925146763990822935513468871272183986123375910675,40891863459698679828946869039144725,5009572180864874260986596542516430320928901654469350561910610168605126274184156506685124802366402412169764638,22792717436045065325895238752115157614653251362,832357948713860862634562705608171698450615808986145883214342989397681881106604123815020141059264909243239113806393669823436262003626607976226624,26936159154215434277492537510207327,169496773159288726130318943305263226751,817178185066507785842864454028725025831353978047766404,5009572180864874260986596542516430320928901654469350561910610168605126274184156427442455178266704661960564733,2964508191527662839098327208491302474187878672247969715852194935501011842165645311]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 19911797142794359540448528421724916462761658730611660494837156341771562374996667098098671198412327021346089960039329639411587573563158482229488328656008072371155900340646074000684172539765798248418542593333354524538235805897895435137452619666134938385976698371229313013329584261058752976071771944256358737509417080227964978650618268083592672502391802579923512247485905978267475155024167120017417312667341093395473153877280748006529781296890273392205469283793111047210102044434583241388612146326432827324764313348810331621211199760131261774203952187760011929833625177867406388631645190012729904337577868929890008352364391384692746046020578576541264953776254485747692270828278249663225250861566153538683531866885012851904380907456564260105232750582640521981552728795346311412602355613286156908944064105216512996153844664827984323491507264391540733334740356089591982944532337108815178185967675488178515834222316929688571812168795455074477697143064497908092859250062653615157211452405662428872676181575377300712803292357449590310601119309106625670904573185036423759199658955907466939405415362095996491399049259010478041261700472519795619931886824849683778283896976858643138834116638671746215622982821940567958145294172490211403045285284857197995953291559837735617839904292772131302914411073436843796123529014288394301960582822572989402994794169170987969618149111776402323267818615544727573505298154445405772206408708259010752964471331725402495852261175998810190640455041523589334176306449288969948478215732909760244837372114234507229301054016142921353545982953142883807421126919909882591577618100978079094896973388250135945871122265966004757584211617308127838890156310284607225276157740859155476118684109834764450611455448717374057373884206584404067696956909102277145302243533620479382568706573355567184232358831059269954028222766848010536833993596350656703277355747573752941006689026670500673774906380575574673593202011223233737617295286170011040193188414037148267025941674637908215587507916480832299282261165686750020865256160487491254893823811263888964392414579032540726018931565591113891686392287707344458163697320750801515918865543678242354695549611817260012578708573420156938864845828124593595286482266478038160219136972630010867630135280896539644265458197921144349625395816474274223961443246859925359412237037627771511927689915219309720022215431948972514171529336204184582299642307741748826335895761136517366308290512951928355077639530114609033257040997873756159122374900996326252093838878687355643951982552124027914086145720400853278977602333813018696077698590015277450694005348356822585177087130698608208539000894921575964089558002780689746853512783502205420169849821244266243453969249613705999227951631966252707804844395978909428820702404776065053807053602456423514977887541624816821161945279957825075769110450047193545055386557969309676910315273375074226976423693741)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2572472061417274668741869414142879174010285033405308646800872324996734510262783412952397448652452520701235068449564237825,4679299420635788317193889191300646741636858886755022173930646602438351314170729331610923102528822439258988549,4679299420635721433150165708476429761576307191026954297083320440101215812033436687726867119434127342057922659,26936159154215434277492537510371428,30831689114788491575878083698663677,314022468434725911711887604800667090669842209795004733252274700078472824592444072408161254489741933543211974107701504,38332820853848377894517529882893909722691653080806550037772956567372663778466240042933294170877690273776971915521,2572472061417274668739408456663573178749346626388609496279832298056350698342194022221678224952069472175270531054138663170,314022468434725911711353571370065085296551101854078307651346716071331872356224856228232175468067439486028550573760771,314022468434725911711887604800667029961447469924412454895351463233111725613156968885374292591067596411627033778561285,38332820853848377894517529882893909730833836521991134888275192695274380881227458829709898532062883842324399497478,4679299420635788317193889191300646741636858908147786671688358725180206780308670831001382513710376035767394567,4679299420635788317193889191300646741636858908147786671688358725180206780308670831003802283810988959910174984,4679299420635788317193889191300646741636858908147786671688358725180206780308670831003802283901080746351239433,314022468434725911711353571371557844252073207284314809357973451950238787250717637347784803714630004043975172682785034,2572472061417274668739408456663573178749346614627812838500729718989600785953443090620056105007973992826122025708327903499,4679299420635788317193889191300646741636858908147786671688358725180206780308670831001383841875964738702254348,55467860934207481298155167662968283885245755933927029853295071942429828543886901671748969271612998264827192385808,2572472061417274668739408456663573178749346614627812838500729718989600785953443090620720719005866450762573920442106618129,38332820853848377894452340255317119659676905186068647809442140295715505238726099012589379758622504334400038215955,160032398925138033782189476850079959059665860740240271786702074792708417664585356558705811111887492703734119901814047486726901838250260930839,3644777173820909614581161566488,172635677713451532995078013558685626206737592049918302396399448115446957122896333016733540861819195508732301606974248127641526554,38332820853848377894452340255134898107489148000302078564319912393214190971113360017486182476754824068799286845723,571203542558079628563707176672442229203718125824587667716143384086712806905606628414990740798215691542814,1414231471828594958295679087072752649885594360538497094033815629555368567504057560825257896493123687493377718411389524896990999191840,9266305612142446978371724005607893552301563513509634431416654257029186051399280326959214601555333754445209891,75909575574670925880579193958743795802477581374523526367487291685120938511861774030533006739395250429423597494567,165507709651093318032273053469594231081,341880301119631300083125304285827469604412057175030796369093845907030251491146091924469527209745992659342271333502919064152023339,5094413475984801353262741927583223431121688536110083253642520481443257151551824996353617541655157735619075271177132941613,341866336271940486555634388293560689669652451411973967117472836000641351758343450805893358801564522583141687611481632150718095666,2572472061417274668739408456675801860112983714073438229045111534470429432184122507333178051091166065572485757287222321460,63885037550868899520112582385961582572025183320572850438188248561060935644769043062447813825348397875480590655797,2911560429999122391222473148948133677463268438289489932070808473170381544913938971507609921861082151237394471859591778901717160141112,571203542558079628563707176672442229203718125824587667716143384086712806905606628414990650721825097621818,1508684767565229673770997635338397308833773149843005756,35038538817944593019120250734193540913760996966634063488004428811289364225236803403294224544585515855481957977785697359208766,2341268975924152968441995332342100778230079,12359181533758600569914420111623316561777223609857573560644,763345603593038953259053650275108508250402725347893575,2572472061417274668739408456663573178749346626389934712461547699643547976368562232262144202216570865558735933376278143304,291121134793357533458217373533487178058,34400779243598298606889139083714891,10740107707003595998961165513645634753774508283381185953858954592293424498189193269519870281550740494240476973355539920304940751298114007216112640336,75909575574670925646918949733775789987080941519259558986244886717802331401459268462508927706380825795796498751832,314022468434725911711653981218613241129580254295892446718066284899499771608348008565228805422175105647843925790138714,36997413005813306931700097079222619,2572472061417274668739408456663573178749346626388609496279832298056350698342194022221678224952071891355273505197319627102,172635677713451532995078013558685626206737592049918302396399488557013868501485886329756488748305894740176354343873881444442022284,2572472061417274668739408456663573178749346614628144149290260253288140637834838129419898777888952199383962036069556396429,6253327184633416716420565401438461603604575653374155202969,571203542558079628563707176678776044714527149795299981558330733417490817872877478952879080034568457265613,26936109645076196025618161952793038,4408295259671477899865841986237726165617416454149641509207116538654734196348393479869323241153997540938907845367571784146,68694852760389709970752831281024651811232528098888929913228330138562094935662945920643982143857187191769146696148,341866336271940488359351857280369476537994207217042667709216240885743235142406102914940644174570297594994608861483257284985463253,75909575574670925646906723041462264927919201561044202582340562048785125405784775614758564346181687868852780769757,38332820853848377894452340255134898107489148175546668414471034676676253944288632096798518993556367373316839809503,13630759780753479773091092093837793,77749396069862912301178756407665401130420180724414237740494120496057934315806970205722039780167458559965836132266156942805899958772188458726232109982181,65989331705034254092224149633523335555695741802546545422173530939356990138730916993773800897717933645876357603815,2248326416552882041053756662248,35038538817944593019120250734193561283125870938363057921872991134680060420406894101928357908532974675012730306647815102767595,18824175879755517186165341242532333,315254382392009683443158561690774020487332670825510360108372865233720973709635637692109471940646158210597299385639407,2069079638509936800122117442144646318006768,271180037132850445646239468687337464305,4287252296636154064207671450500425848901190625225232309883444629653849553206920722778922434875461276340692172489596445170,636938805896519536716457326602094873658943646732724999602743146906018800208249493056297025406900487497754573782086412444557340285088599493910570375992943097,87978741719538356326397937951264510403496898378590726941585977516439382072996482832126282820593391089161786788114695267177142142862340945691836313346554,4679299420635788317193889191300646741636858908147786671688358725180206780308670831001383841875949342586675709,546358740286936929157910732797225383473740981132940687880091116030,2661935542033695720422511994693133781373847948901327566042274859753588678254853258128094597546327534753366725976712447554661543682559]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4247405013887423202053414258550138650650776078974384792824613902810951568387382848831235015716440583862941962042039298884074950781319933079835263552311267429812967758934391754802185340926355344004439850637534948504720507828056243432345679958087917631987684440436469587526349491250112437207937860660679904863886222674453164651619295731043280702448045721970056985380178808625286030158831804901643305571984689600701100356242036360957743252867438128354080304428967717243926954239723381806826754590009592812673412864179591556010863430478748308844054137370187689118366419978085163653816691674729265115202012752898558416500314155496982488644638573232003614805897356662805031798121609870167167569137122986678061137596604175885692302194747479720042787143014636430442087524718763703732634259231531355166915197192244037626869531623328854210950621125607260977151187662680279069390850324627077850334239187152872966134536739444966656007107604280423966558696105580340774763519247424097056415832957770800444724313530466048475126733535737454924012344064186339388698691361745134399303969543434189418464271417430112420464611516044900385918470979927918451609292699675377953684825694756573832129128141928467653791107606890812290237090300374340685447672761561260799298321278982521105696345214840207986600685132319374513869290172993236452259264202298768580026071863872198277810120786413121090772626593821960420667894071533894654711346349688851752940192325128031913190919048192313563338265384644726321377070447855653215316197681527319448304052976479178703342750738351167053109513853559349144269964559449310342490028462199816578002073489083710241603394585694997187467064905133719681877725752943528866511979523580969321006569212762814246693122299190506191715955864042253193396884353997955547624316192019991158499013206684700958020216286523375779598132106609602906250611297231093151268504868505265308157671821142507190646882400754160652313471669963982452762725853852602175596775381191425375069527680959917094113910096869099876952178107488387637586486071460872573965263776434934582178501495176659867921587788940929031697701521928697008026190583392091165034435423067127186665317853585905880294359935653747160843736519083404135416590236567728248260367298360767142235386237796677848952201762465121553080448199848648385286502557391441344823292333210958760753748866595110827072667181626430270257379364591459992378589384460507444574680803559641904322311484776072644940439838397587671302526700460129961489761030148287734109006348504358845199276660366208769331762236679236703522824248536435144063824949053441164246466823852712279432994162051026715668275264746780025230655084119580084691865955610333438746124731761943306056955557770223152248610692702834699063116611328501471969995010048644689402218906093552794050137039562860944232552540151006658557564828853526349438754990640007578442253294677354843204873399332060524124385431040968452652252732013049363238694214793674235883021850773658024154854563126696098108017504186634638336361410552024357118856518640650884047383476369638118369499418515867305825597911478346777005224127798987935843123156823502045371105490767712)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [27519027172955515206042214105320758106036094275002833896872796363550429185880960481594431063990487935202327095402797608313346,3359256246698671289800074964028412854740734164429056831733643412233441332669677716076020086065846662392097680890693526192,141425327583170496475174798265771462193552325924273168749024512269871356789236995211098212336641292536708942529155225194976457646748492473044,38332820853849744926240894101565564837400791070871664921456015613854748036123476800396138639233642050982080783101,4679299420635788317193889191300653979194602922909453914400351283566419308525629333307775634695777608829871074,73925403363101110968347286783659743532377311322559114250724325,165507709651089690663923809714752136169,4679299420635788317193889191300646741636858886755022173930646602438383982608155570476891677632593367308280815,62990697561965738613612510250174005102960073997344382318115753607881777752728251066961653655638743343595263971636877875827908999989579278976260922557430437922317311]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2180009331822388812912922718355419005957603650699858046979207369367195823888866247835089499910340949916725522732420777052957399833421924452543170267290348512736908521137010005568180634370054416559510915934777150720694258516784354348169407884590522880094568875183886427438980118783571424961831635044455081943812700072675253134680551628413096061267802852892879035602584461827823554707996687975348621375072164117363154754290300021656212677151645688956385071897362314984019217759728977496980818720136096390281462057695018319617388269794654361129523856118210795240702935675722010967005303961902318159648109766167816386825969306286118693204997062847053727670257210927905243050486256476287905637270827480569741500020474310731974277088815673294071868931237555683743935858863052221920204977401221386443558278526182694103296501831547933839183772168324681179656019499831143238979989517892076684715854210395368545123198833944085446702509078728284292121124260660068241008565517481303821440709789003543514466268003943564911419367298228339878722508878776809996069943475732695071055140583274953860062881678507760306507262559835008071747361422409348327586300266039503042770392567029225684748769104093095939627446163485757695277865107734635598585646980051339981026306301425094011517789477793153139928084405028372632556752017407969191601471507471132167578969862768896553231936149115418440619250419936006401055209358102428081364423081379442487427283428624106456398575102954213262102735431421467480064620368418098639757966146044704798176579449306428284498779352002703604546070545578357181452400332844236241448018130431598682465822252552824942023189612025362793851465294031865561437373310668010259391796938843851142073189236732415149084879847427034353599134603332147914906683707274374658321000716842462378620579516079104414017792795805793672413975217056575179528413182045789064618016601345525359152070576445045032673116291500146716943610448771569196359431646993716582504034146440357846017699592098972011897327616089014327055458832051077332499108163100481137401129301602176916949443446301717870742311084204213193376864125101593523856095068352655630229646825116230611603567768703298105406872340793169303308035032135995450984314790867603834967814302318873824943812719602246316062333569193885516124330793157060156977777172293806427928367335549821311884857995903784974321661258223953231697179528766348942363327865762620686897878342143448137896139165451894963661640684271514125341429253364775090484921606300157097594968067875372150116519542916709144785788935247966766264962272190182159056231289247526649014593772531233166173337731237639312487001193072865951909181604707929049911627886630510432412735275451544204450736572055388894340498548551672934060856830374729314083425816883741382524379881794273512533470980964497533285982171502974730756443577)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [571203542558079628563707176672442229203718125824587667716143384086712806905606616325732454573334327305436,1131140821794732297164517090528307097472900693541159709025094054554647424652083350045358752284483784910045,9266305612142447006906639887541967261044626629340252902255380664727512528308601382089267695819863416983626976,3644650234838350151290476471521,6253327184634576518511742676912530903719633729974370215138,25453227270485988334317478767718377131541503953727588982033168382696352045984043276895477435923537354008367741253386797950181,314022468434725911711353571370065085296551100418434184387296108275097386726904749490054851633096004203201390413194471,2782314140142219888414946100695181196436715,285799435537611493009426565084386632940,46359122283477600239406390441406109224881775471729039030905141418090467403961841976040800597716074188250653031449234212234480,355415091552627245022274554314957724299715385533385001473487362447556340931859356194947553434656976329413161008202458556354634993,1311048304077587402216939149614945648654114780685946269832548807769042704866163765932485626547992899131692890682954962409915893127225980691260658,983317668810997219267725900010789775116872090723672839721694773891037161154192727650220837728557715268851,5094205383538313009673869435393224502647704652129994946818068771819566470498379963405863503627048979500669101099505001719,3359256246698671289800074964028412854740734164429056872176855024847464500229297196132349139465950204830590759159675856120,3288119871729151351594240877818,10739592495060834490316359224163164360608390268384219613738463705725373656686508424451124156563157745170412945631817164426989479218600632952706671873,123562539094881661533034616363115862757277235844021638607455460861269865472968509154446028436232300999513919175862817518285782601122390844677,2099701067581046917718372099335,6991154985080296047018345796057433437777133805110745452819886925835427639124607301605277145103618235785389323,24941916398499091730348158161446959977192260374006638083725711720770011078784442203610241842724060215811355629070760366727252338561623308,94907467507472456501782861622920308035263202195093467016887596568038162866530319409566052965364577080100984461554516746400643126775135708433,244597342475807344244186972260715111699,38332820853848377894452340255134898107489148000302078564319912393214190971113360017486182477492729875938119099668,4679299420635788317193889191300646741636858886755022173930646602438351314170729410843921320071618549501764885,6253327187558293417030535966263816355973608539648710583574,51227256296516949740917271769395223366943820362416606689010967,51227256296516949740917271769232964090114606999025028678722840,32291319492581300602383184215647513,763345603593131510062856145537170546143624166301410586,789893414770475431436220377754406128862179988508657136335410603291,2572472061417237903329465608011537415914064102472436001135014603006572783578176250871168842514704757376584360523869562140,101243350115503580277156763450196662363873107466469013605229853,789893414770475417184438411565961891891940948226257307163478631710,28162481990068220190544435270776066552709720491863926444933907351460029727,28162481981840295448724032434502607475352282462349059637967784124236604704,12358807387146120700188861082124611892061542813150999913761,101243350115503580277151317603097931563541820568943045033501986,197679515819065162477264950740364125986033970423076,592299738460408363490083721093369357071950585637266143250612130475088420140845410920607150183234160861239551476213029,2572472061417274668739408456671727788160314741899907364866365804864232126687713511633959597586221967162622762874726098214,6147287493794098705271383069841609791155526171485269591732094449919271,46359122283477600239437747414909661004652844023187033249538351706366391356412014864517385213490983718941472515682876918965544,45058037954824697313278391599802514045364517629563796011953735833716794665,1295921544093933468151559152803756329313582,27098388731363889594334392350909745,343615416747318744807315266922495681844,5476927231745397069238715458869,2248321579669120118593408836921,67236926099745334816970298707111271041130211419457,141430506331263815887784692138688666381170643874799807154244848284356186486680308925292340752011517920347097945713777416090970764579772147011,75909575574670925880579193958804556082025306926104382796479742289606719084940291336649673750945285568954940630341,6253327187192918187392822432251633452963176810426622125384,571203542558099998923470521533305907579479319543601562175229587089642520119994585514343902659109160330570,33184547810311045284024093710755147,1388517564178885343582880772555858476574030,5094205383538313009674417282693140779819618937775413278036212574837754901794313444029378384882015341503595482002554463574,1414231471828705922969578495500457936948379279324152539574638120025512383398309141761203549413808352771047433141293593921049086502235,3557465911789392786019814207526936854167208061270122288785762003332251252889658722,1600855086957507625270487396411640268301667,291121297052634362819298852684756264293,211367616681540250388610334545190790502,2965866616833868809344681027668579014510818047552729812200847650885425100796693007774414794182829165977788682371489441127,166838073610385769698006578824107369832,93181925693408423433185118565517545805521981646185,195416880732117629594675019385845949802,751348862987041397653464590033461295030968032300442987,2384865665699124219850670960295228903105900,9490893074934437536764984913045092911428244717335722380431411193366447060035030542690678684102472968745829605984204117960639197257203375356436915565,314022468434725911711353571370065085296551100418434184387296108275097386726948316932107861787331132358196805853357497,55317554208909955971570240904773766323635895691978191825559165633190527658911455445069907370700949961056922478012,3722385135804642810220438597591336400114761722764389520534356533542743911523630537416460050865342817546971052252659295678,2351432413452250822138929956939400129292686245213972976510176329156615969612996343445962859030981824248527158947840225708933434680787,75498940026934314765544702707187849136433741987811612061402201465894882291408242395051904093412436909000373394528801587677385751139341263269354713228793,11585384217221419906286543900182272412702614055631858660997230302698268456819151279243262851151319355763986144585541995532273124364101119]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 8616285403843326249827135847885997312314213262638887498262968968956664080352325715713098473109663368283012279860599335944817125079506221879246482918478188737656741872878000734535292710608204950866409832104012574068523544838881553672191909604155882385303829264799921798618708821293287486764783903792177718871175912999442850515929901767181463345726074806639773828063704644957173918468449109184259810733790093415399823040825504919240824727060061103044361453816700624334157779927667820041422412271109656686598578530644697920721124126745350590471348603477924149484133997500988219110290240356871201515405398726923197922738662411540191406726774171945100336581160474957322111189732230694001123039111764870695752534791676274849331694693430658897307569051649425736413125102501669735779252664724225315060931231243845331995600874561758972722037747404767422910305918833271673974887362894286882591864800644774616318084480416298903380599653074082085847879963554280724700687975557122215175480239626637520484558079737778727365002402369845274177244404502886961442861264722506520647026782184264866759448147825903106414732833442871959361810424304389761682828635036156164378462728802717249977079164214560356590281244401451848042076137097098720396995340781530126926948066163247621076787549013546277551941833529733770947120572574035337654526114633769253388309176302105576523224839767734360734422574293875913658907565389109909971062381261282860516648864517680118762016875555512266354336604647948377286855755861120479417946725019947493274704372654410482754860417754670141137578304497994257187870250714629792954918621986517697408837638713119260995313748999122693579222347740266371653750376082998926896205935402959169028410040498923569223901139860371734853813041075810072108593468722723011402137880762351814086784546606066607694602975897986754874059704180777808236412449333641454991266165874678782492911718181665349503735383455760355254923159020382128838838485023890065046223400579358010741604836993035919078258208542339915190808916201744406077908250363061151593706125424081114739495649505061309818410738694875311243531390898669665608526334416944663629713582845273863681257016194537122519799279732489259479955277096476909989952632164460713705051397470231245075325533618102575369566296139784792136557118897579958084361980127876412423342999530419373065182987235767976878929668790518500592055378620968893252383686380449221272935179409906755789238141809829348699455745281608635341446287665183933100833302913511634723274443432643378908596112194891013693718733460208772342990988818394460754847029783550437621191853322402137843011740442967777168941067847484298069963843367833073064151348696736960046752265758198223779153553802727927795118825744435810408197746132428686570469928074114259465593768618388053243322572974651027953892403266758990325779935411091483329832429849212676470809213848247338281317299101528426284442421803794345790136395847485430515998784279162964613031686928030867371152169628045413085938074847731445170571880466955139853385030607775473990213798400056805465102770016050976567830146474838825333418626403270719585603951725114102368858538039512791338439915910221036)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [91717390501349158767269027301491350861199037507436,69726994941171829658655661214897733057094497781321736781755784190272559436719556623842022399265580978,379282642461150710796080213304137842827163695599549844593303924541121006697211200276312114612007586936182339430098867,571203542558079628563707176672442229203718128637023508260292766151389756187598158007061778787818696452038,4679299420635788317193889191300646741636858909794496677765992618733255210255857296121848029073434947614779335,4679299420635788317193889191300646741636858909794496628726135311024811742788752427311954153273783037739509704,69726994941171829658840936700413168131934953822892232137392719736855772039602208843285819426689099721,8807605888944432684214117766574057289717054646990318743698330947995388803976933917875329114368866677315184586,7908554431476324651662674154178268214095759800780870338155466610972261466509283216383431032902501185936795595,9247957623214526434814749970296368728096274055824307074520270891208287065448630999768128374092576136385112012,8807605888944432684214115945136686294888067199720787088786291075461363470272778183243292824326182821320304589,38332820853849744993039385298346002109504680333718760332855468046888646521852310693264805459961194807956183558094,38332820853848377894550130416415685715231762508184841571541881015062706105373259110818614468169765484984608597967,9247957623214526434814749970296367823249721006194232286674038323241142147298440312341769446065000299402209232,24214229234569233136382645029356223803305563422250355813860373564373512675460769103403644515003632013207121481226210294133028293076690897,592299738460408364037463839035166588917327522562264556713144746749532805313937286353675008802911769986254274591565778,314022468434725911711353571371060521015663420642078535750288794539090835777308778275629764340901873856796254038763475,571203542558079628564739286226728241069081276240770582903677521662224352245638119209078948555871458797524,561516921119475178519969360810851901591874801530874418435668565657552923424537267948704269607409941003973264058460117,46359122283477600276171804759123382497775132369096880443130656216124657184627308557743411728617512544663093519453613807740886,502413911824883458334452311399289652058788327498791948137058332665194888289763088708084886341062975421296586013124567,94907467507472456667379724432507279473756723989309224650413134903942287519435698131504771323913793180884646406234067725543312060877182707672,4842171682817032995964167550984328798820873923702454938087940400811053025826090879848957419727476974465001955765344380889,4679299420635788317193889191300646741636858886755022173930646602438351314170729410843922648327268247183402970,763345603905385520919946915908652964167430878542866395,4258743457023603474582140594142,38332820853848377894452340255134898107489148000297141648839856969002743053055197289423029084999324370631988979683,38332820853848377894452340255134898107489148000297141648839856969002743053055197289393316103548450809572657047530,21073691127130314086360275552366455179544792378141745217558548472590391567633108861304302232430382690296672611674650388310015]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3423307507774082153277797593246343606619028994908141447852862110840349329719728488030285016275438457255405567603628956900532271109440079469143711063275696871727808939282396933345468035608826355986717324837961111728448680683549503267276568450742309068622549733400020872942509262736144639220455275029878062303168641231323623745884573946608124802796060148730845477503621432269714624259042823285324662884644089832292020773900662044995033547363596437248592274595295215152134871783403411431333142755047703060896954440106906870345548651693728221243717660153676206660325743006119040927781520153250754102302759563878005112937098480751933190792134653689913677207648790884221329230066801446685516129322785616205786968154608137983681840444585175375349246086793400045586560639608564758113808966239546209391129698112283357558133939515490764041924327236549897308970511922735935706495861852812701620130024785819150791452160794834974955739159926168571780578034601276479127586977792525291378298360863141386826730128962194699422734750669251457249618433289720268135122755964409768242922590124637431638994536659783245231660350339964715603266387236798446341574011175298860218689950342901235522894997629616680076056307345865871414346694481414501879496004167743735767458448321283441038629232240902066541482871989922188853117290294894348402470215149194856184070636322858745442424505003113562801315600429768820173411000050204415923825831532976239223011277458469011070543097857559407684285256525590725650316715492358773941153953622910098769435691364898861708511163277873547106376656257321005668444168949776756363058267901500226986820114405944405542040392931639735777749069590475751755110979249415956218119511330113308608627449820178005157786403375400016334354392429006769445953989668745565562362627468581285969188106705258126247616045867542421159856594613987320972467649169791564910318424388775204470788746077423018404905248325437824363570318814255046175128043148287669372559439202436118820355923734429033285682353628106929583597210381440307883202808933764873595314420471149539295627195114657861930084822631625175292333202909801763040872181594831379568377549199151001464238651453786911342103372764364941257408039592085343420200358335110067680794983698093526927569496696239707734835085132764299501351712488514047952043952071568207870054548349606122820258658984561200701104049884259924933589650793738711501532829484372621506863602897329593185785154156473009926961637988457344717644639763516946626981297252315106892955186799264465122779252898853030865267864590005413626346741643412204132440948792360903210700061403532075554828599500669489230039845124329368546855683139894479231722527794265625202388893229922746880464783127060908472035701895389862891513970525954374726361723433714699328307271751869999026800963682972288257647086990641517047829654729683469514598171030598503061545611334790847210794111152946898469136214112561205112845407460)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8511596062154764362628864894396695929821105686196501071991672874789130790615180251905250906188182]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 407 s12 10240 (Replay.Compact.unpack 407 10240 210422519156500329391295775570091677768383572010401053653605840078596309792357172897148061421274261605250843877328152764316737363846723659632365053719621524827749312922579704632939240979538718073973798079036622083593358755706571284584272885067968841709949868781023850042975477879861767801002869796925940427972239758051349655370925950208916428690455665828931361376044675281395073566066185039581059678545745210742225231733464420689421309695467026283643821747316329567126417319741181841219620111629646358635760746263696815652038725497205980685916073889895821742036531537016729774455711005330989877128880513817054125187446330401792903910080530982733427072704954282862485795471326018048693226741133609700827926351512010365749479372177870837963440906387422425453250400587483931119907330926500481912227397858051769480451207699586166857924758328739691914695022686939295096091403427755746427141893257067324761298580307968555198660570240119344410579855638405750011971909500001984446742747010182790099767865516629108325291720728819180147948415736929496391194966238389652665839674014513157642804777872746375754570600177559157033416282883249479481040525223635830474325139145115376190636770762054748837969260155683490215196228193713467708295370059689235580817025990050079107339449364871915488318549681690332230393844587210318312536488832339855581299463828493049689336035576919364681139061961069699851761860045966542866882175153977232626165749312995076020786028932970415614280879869621245330816877838947604570601333558256658049014086563653604509400576406226409600737991173877829690147083367588580718089394094682533034034310637238963523500708931365241984891077032904637562523013302513225470430405937074951724276710681423078561304203634263519412539448479863864739005971614955995870258670221068107343423848416835543580201347713867001317007268737685844032958310859058026812847522812819427075488881251077001623017210579642121853548138040664448274460392006540330594273564524273417650447395747232838637366991308611921899973105437421427394920459029177367078156392542394007497451270185531661020423224250630785064777323609845476515792613227442585458695105125643926907663938442996666864214041338410796347113)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228273314505726769588634624928951072577934662849387395721461768 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))) 10646
  rw [show get s13 10646 = 62419173374090228273314505726769588634624928951072577934662849387395721461768 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228273314505726769588634624928951072577934662849387395721461768)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b38 : f 38 = true)
    (b39 : f 39 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b96 : f 96 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228273314505726769588634624928951072577934662849387395721461768 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228273314505726769588634624928951072577934662849387395721461768 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=65 ∨ z.val=77 ∨ z.val=79 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=183 ∨ z.val=192 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b32,b38,b39,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b91,b96,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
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
    exact eq.mpr (j4.mpr trivial)
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j13.mpr trivial)
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = true := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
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
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b96 : total t p u 96 = false := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b32 b38 b39 b49 b56 b60 b61 b62 b65 b76 b77 b80 b86 b91 b96 b112 b113 b124 b125 b127
