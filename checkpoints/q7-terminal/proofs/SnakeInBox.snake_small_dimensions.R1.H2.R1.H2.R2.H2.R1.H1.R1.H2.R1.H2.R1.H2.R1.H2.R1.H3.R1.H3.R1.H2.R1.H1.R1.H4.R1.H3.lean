import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (leaf 4243715) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4276485))) (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 21441080778755) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 39035280089091) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 57729259741193) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 668530539777937239348428750854) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 4292879) (leaf 4342031)) (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46732801122309) (leaf 683387635040142859982382211090))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533))) (.fork (.fork (leaf 4243733) (leaf 4325653)) (.fork (leaf 4342037) (leaf 84116465000473)))) (.fork (.fork (leaf 85214231765019) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4374811))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18143888236565) (.fork (leaf 52231030431771) (leaf 35736342749201))) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342732817)))) (.fork (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 70925010083873))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (leaf 4210983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 4374823))) (.fork (leaf 57728185999399) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825))) (.fork (.fork (leaf 32438747504683) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95110776053773)))) (.fork (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))) (.fork (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 96210421866511))) (.fork (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4358447) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 63225610018867))) (.fork (leaf 63225878454323) (.fork (leaf 31339638579221) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4243765))) (.fork (.fork (leaf 4358453) (leaf 100609542250535)) (.fork (leaf 35738356228151) (leaf 35737953558581))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339772813353) (.fork (leaf 35737953558569) (leaf 31339772715033))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (leaf 35737953443865)))) (.fork (.fork (leaf 772530199529286403885239795736) (.fork (leaf 4276537) (leaf 4374841))) (.fork (.fork (leaf 34638576115739) (leaf 35738222026797)) (.fork (leaf 35738221977645) (leaf 35738221912093))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 35738356244535))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 70927023349823)))) (.fork (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (leaf 4243781))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342085) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 57730333745221))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (leaf 4391241)))) (.fork (.fork (leaf 817101480593356629586108497930) (.fork (leaf 4211019) (leaf 4391243))) (.fork (.fork (leaf 61028197523471) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209390692394298373619726))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (.fork (leaf 4211023) (leaf 841863304062557166928214392852))) (.fork (leaf 53332555800661) (.fork (leaf 4243797) (leaf 53332287348821)))) (.fork (.fork (leaf 53332287348809) (.fork (leaf 48934106505241) (leaf 53332287332425))) (.fork (.fork (leaf 53332287332377) (leaf 53332287234073)) (.fork (leaf 52233044189211) (leaf 51133398212635))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 53332555817045) (leaf 68725987057755))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596)))) (.fork (.fork (leaf 4325725) (.fork (leaf 4342109) (leaf 53332690034767))) (.fork (.fork (leaf 69825498701915) (leaf 53332690001999)) (.fork (leaf 69825498701911) (leaf 69825498701903))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 53332555800609))) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)))) (.fork (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4292961)) (.fork (leaf 4325729) (leaf 4342113))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 61029808365607) (leaf 56631493189671))) (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 57731273269289) (leaf 62129454227529))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129454227497) (.fork (leaf 57731139051561) (leaf 62129453998121))) (.fork (.fork (leaf 67627280851043) (leaf 59930565173323)) (.fork (leaf 67627146567755) (leaf 62129722712109)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 69826572574799) (leaf 69826572574767))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856700463) (.fork (leaf 69826438291503) (leaf 69826438094895))) (.fork (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))) (.fork (leaf 64329148555315) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 921101138278652443468940214356))) (.fork (.fork (leaf 4243829) (leaf 926053502751125314043747418166)) (.fork (leaf 4211063) (leaf 4301323))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483))) (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997098901619) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 137997233119347))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4325757))) (.fork (leaf 70927023824959) (.fork (leaf 69827243663423) (leaf 69826438225983)))) (.fork (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023743073) (leaf 70927023743041))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 108311090339971) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4473221) (leaf 4538757)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4473223) (leaf 84122371432583)) (.fork (leaf 84122371432581) (leaf 92919001391241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 970605443289473469417939566600) (.fork (leaf 4456841) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649167888))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 117108525703317))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 134704470073493)) (.fork (leaf 87421443301511) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 101717107744919))) (.fork (.fork (leaf 119311441272983) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))) (.fork (leaf 136903761797273) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 122608365592731))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 105015642808487) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 103915460059181))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119232573485) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (leaf 97318390046765) (.fork (leaf 103915460010029) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 1064700371882245078263190896686))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 1074605100974796305447552958514)))) (.fork (.fork (leaf 101717107974323) (.fork (leaf 4407731) (leaf 134702322573461))) (.fork (.fork (leaf 99516876496949) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 105015642841239)))) (.fork (.fork (leaf 100617327796375) (.fork (leaf 135801968418967) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 4407735))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 106115557138605) (leaf 139101174472877))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 106115691405495))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 105015911309487)))) (.fork (.fork (leaf 105015642808479) (.fork (leaf 141300197744829) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 4587973)) (.fork (leaf 120410416455883) (leaf 129206509478091))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4440523))) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4506061) (leaf 4587981)) (.fork (leaf 114912858316945) (leaf 120410953392339))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441764563) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (leaf 4407767)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026649) (leaf 138003542139035)) (.fork (leaf 138003407790235) (leaf 121510733455565))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103053766861) (.fork (leaf 139103053717709) (leaf 139103053652125))) (.fork (leaf 1183547452611514839355532492894) (.fork (leaf 4407775) (leaf 4563499)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 130307766132963))) (.fork (.fork (leaf 128108474425541) (leaf 128108608643239)) (.fork (leaf 1208302022488926717672722595944) (leaf 141303956250857))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473321) (.fork (leaf 138004481728715) (leaf 130307900154029))) (.fork (.fork (leaf 139104396091565) (leaf 139104127393965)) (.fork (leaf 4530727) (leaf 136905641320661)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869))) (.fork (.fork (leaf 139104664330421) (leaf 141304224751861)) (.fork (leaf 136905775538391) (leaf 136905775440055))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775308983) (.fork (leaf 141303956283609) (leaf 136905641107641))) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 139105067032699) (leaf 1257824460501553204927940493436))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4522493))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751809) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1286173) (leaf 1351717))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1695823) (leaf 1777753)) (.fork (leaf 1794139) (leaf 1810525))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 137998441078801) (leaf 138000991215671))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 11677319179))) (.fork (leaf 12080021515) (.fork (leaf 12886040640) (leaf 13690830859)))) (.fork (.fork (leaf 13825064971) (.fork (leaf 16912449547) (leaf 9866182672))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (leaf 98965710602256))))) :=
  ⟨⟨⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 38 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 112159850332176)) (.fork (leaf 116557896908816) (leaf 138548129792016)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 12886106176) (leaf 14228283476)) (.fork (leaf 16912638076) (leaf 11677319203))))) :=
  ⟨⟨⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080021539) (.fork (leaf 12886237248) (leaf 13690830883))) (.fork (leaf 13825064995) (.fork (leaf 16912449571) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (leaf 138550143057966))))) :=
  ⟨⟨⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩,⟨(jointC h 16 0 38 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 138550545711156))) (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 112162400469046) (leaf 113261912113206)))) (.fork (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 13087801408))) (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 117660629778496) (leaf 138551351017536))))) :=
  ⟨⟨⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13690830915) (.fork (leaf 13825065027) (leaf 14227767363))) (.fork (leaf 16912449603) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 138552156323916) (leaf 116562057658446))) (.fork (.fork (leaf 117661569302606) (leaf 138552290541646)) (.fork (leaf 138552693194836) (leaf 138552827412566))))) :=
  ⟨⟨⟨(jointC h 32 0 37 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩,⟨(jointC h 32 0 61 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236427) (.fork (leaf 2433035) (leaf 2433163))) (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2695179) (leaf 2891787)))) (.fork (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3285003))) (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3678219) (leaf 3678347))))) :=
  ⟨⟨⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 19932512272))) (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 24764350480) (leaf 27448705040)))) (.fork (.fork (leaf 29327753232) (.fork (leaf 30133059600) (leaf 30938365968))) (.fork (.fork (leaf 2433171) (leaf 2629779)) (.fork (leaf 3022995) (leaf 3121299))))) :=
  ⟨⟨⟨(endpointC h 4 0 37 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 25 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350675) (.fork (leaf 3580051) (leaf 3678355))) (.fork (.fork (leaf 2236451) (leaf 2433059)) (.fork (leaf 2433187) (leaf 2482211)))) (.fork (.fork (leaf 2629667) (.fork (leaf 2695203) (leaf 2891811))) (.fork (.fork (leaf 3022883) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3350691))))) :=
  ⟨⟨⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3776547))) (.fork (leaf 3776675) (.fork (leaf 18322145326) (leaf 19932758062)))) (.fork (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 24764596270))) (.fork (.fork (leaf 26912079918) (leaf 30133305390)) (.fork (leaf 30938611758) (leaf 34159837230))))) :=
  ⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩,⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932807220) (.fork (leaf 22080290868) (leaf 23690903604))) (.fork (.fork (leaf 24764645428) (leaf 26106822708)) (.fork (leaf 26912129076) (leaf 27448999988)))) (.fork (.fork (leaf 30133354548) (.fork (leaf 30938660916) (leaf 18322210870))) (.fork (.fork (leaf 19932823606) (leaf 22080307254)) (.fork (leaf 24764661814) (leaf 26912145462))))) :=
  ⟨⟨⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 1 1 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925411382) (.fork (leaf 30133370934) (leaf 30938677302))) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 21543518272)))) (.fork (.fork (leaf 22080389184) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 28925493312) (leaf 29462364224))))) :=
  ⟨⟨⟨(endpointC h 26 0 22 1 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 35 0 (by decide)),⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133452864) (.fork (leaf 30938759232) (leaf 33891549248))) (.fork (.fork (leaf 2236483) (leaf 2433091)) (.fork (leaf 2433219) (leaf 2482243)))) (.fork (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2744387))) (.fork (.fork (leaf 2891843) (leaf 3022915)) (.fork (leaf 3285059) (leaf 3285187))))) :=
  ⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩,⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350723) (.fork (leaf 3678275) (leaf 3678403))) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 4169795)))) (.fork (.fork (leaf 18322391116) (.fork (leaf 19933003852) (leaf 21543616588))) (.fork (.fork (leaf 22080487500) (leaf 23691100236)) (.fork (leaf 24764842060) (leaf 26912325708))))) :=
  ⟨⟨⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩,⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 7 0 (by decide)),⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 35 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩,⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449196620) (.fork (leaf 28925591628) (leaf 29328244812))) (.fork (.fork (leaf 30133551180) (leaf 33891647564)) (.fork (leaf 18322407502) (leaf 19933020238)))) (.fork (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 25570164814))) (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 28925608014) (leaf 29328261198))))) :=
  ⟨⟨⟨(endpointC h 37 0 11 1 (by decide)),⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 47 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩,⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 33891663950))) (.fork (.fork (leaf 34160099406) (leaf 19933069396)) (.fork (leaf 24764907604) (leaf 26912391252)))) (.fork (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 33891713108))) (.fork (.fork (leaf 19933085782) (leaf 24764923990)) (.fork (leaf 30133633110) (leaf 30938939478))))) :=
  ⟨⟨⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20738703484))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22483533948) (leaf 23691493500)))) (.fork (.fork (leaf 24765235324) (.fork (leaf 26912718972) (leaf 27449589884))) (.fork (.fork (leaf 28925984892) (leaf 29328638076)) (.fork (leaf 30133944444) (leaf 30939250812))))) :=
  ⟨⟨⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 55 0 (by decide)),⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩,⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (leaf 4243715) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589))))) (.fork (.fork (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4276485))) (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 21441080778755) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 39035280089091) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 57729259741193) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 668530539777937239348428750854) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 4292879) (leaf 4342031)) (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46732801122309) (leaf 683387635040142859982382211090))))) (.fork (.fork (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533))) (.fork (.fork (leaf 4243733) (leaf 4325653)) (.fork (leaf 4342037) (leaf 84116465000473)))) (.fork (.fork (leaf 85214231765019) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4374811)))))) (.fork (.fork (.fork (.fork (leaf 18143888236565) (.fork (leaf 52231030431771) (leaf 35736342749201))) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342732817)))) (.fork (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 70925010083873))))) (.fork (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (leaf 4210983)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 4374823))) (.fork (leaf 57728185999399) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825))) (.fork (.fork (leaf 32438747504683) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95110776053773)))) (.fork (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621)))))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))) (.fork (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 96210421866511))) (.fork (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4358447) (leaf 26941189365801)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 63225610018867))) (.fork (leaf 63225878454323) (.fork (leaf 31339638579221) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4243765))) (.fork (.fork (leaf 4358453) (leaf 100609542250535)) (.fork (leaf 35738356228151) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 31339772813353) (.fork (leaf 35737953558569) (leaf 31339772715033))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (leaf 35737953443865)))) (.fork (.fork (leaf 772530199529286403885239795736) (.fork (leaf 4276537) (leaf 4374841))) (.fork (.fork (leaf 34638576115739) (leaf 35738222026797)) (.fork (leaf 35738221977645) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 35738356244535))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 70927023349823)))) (.fork (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))))) (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (leaf 4243781))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342085) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 57730333745221))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (leaf 4391241)))) (.fork (.fork (leaf 817101480593356629586108497930) (.fork (leaf 4211019) (leaf 4391243))) (.fork (.fork (leaf 61028197523471) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209390692394298373619726)))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849414) (.fork (leaf 4211023) (leaf 841863304062557166928214392852))) (.fork (leaf 53332555800661) (.fork (leaf 4243797) (leaf 53332287348821)))) (.fork (.fork (leaf 53332287348809) (.fork (leaf 48934106505241) (leaf 53332287332425))) (.fork (.fork (leaf 53332287332377) (leaf 53332287234073)) (.fork (leaf 52233044189211) (leaf 51133398212635))))) (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 53332555817045) (leaf 68725987057755))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596)))) (.fork (.fork (leaf 4325725) (.fork (leaf 4342109) (leaf 53332690034767))) (.fork (.fork (leaf 69825498701915) (leaf 53332690001999)) (.fork (leaf 69825498701911) (leaf 69825498701903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 53332555800609))) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)))) (.fork (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4292961)) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 61029808365607) (leaf 56631493189671))) (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 57731273269289) (leaf 62129454227529)))))) (.fork (.fork (.fork (.fork (leaf 62129454227497) (.fork (leaf 57731139051561) (leaf 62129453998121))) (.fork (.fork (leaf 67627280851043) (leaf 59930565173323)) (.fork (leaf 67627146567755) (leaf 62129722712109)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (.fork (leaf 69826438291503) (leaf 69826438094895))) (.fork (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))) (.fork (leaf 64329148555315) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 921101138278652443468940214356))) (.fork (.fork (leaf 4243829) (leaf 926053502751125314043747418166)) (.fork (leaf 4211063) (leaf 4301323))))) (.fork (.fork (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483))) (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997098901619) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 137997233119347))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4325757))) (.fork (leaf 70927023824959) (.fork (leaf 69827243663423) (leaf 69826438225983)))) (.fork (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023743073) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4473221) (leaf 4538757)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4473223) (leaf 84122371432583)) (.fork (leaf 84122371432581) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 970605443289473469417939566600) (.fork (leaf 4456841) (leaf 111610833232003))) (.fork (.fork (leaf 95117487743109) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649167888)))))) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 134704470073493)) (.fork (leaf 87421443301511) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 101717107744919))) (.fork (.fork (leaf 119311441272983) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))) (.fork (leaf 136903761797273) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 122608365592731))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 105015642808487) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (leaf 103915460059181)))))) (.fork (.fork (.fork (.fork (leaf 95119232573485) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (leaf 97318390046765) (.fork (leaf 103915460010029) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 1064700371882245078263190896686))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 1074605100974796305447552958514)))) (.fork (.fork (leaf 101717107974323) (.fork (leaf 4407731) (leaf 134702322573461))) (.fork (.fork (leaf 99516876496949) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 105015642841239)))) (.fork (.fork (leaf 100617327796375) (.fork (leaf 135801968418967) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (leaf 4407735))))) (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 106115557138605) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 106115691405495))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 105015911309487)))) (.fork (.fork (leaf 105015642808479) (.fork (leaf 141300197744829) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 4587973)) (.fork (leaf 120410416455883) (leaf 129206509478091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4440523))) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (.fork (leaf 4506061) (leaf 4587981)) (.fork (leaf 114912858316945) (leaf 120410953392339))))) (.fork (.fork (.fork (leaf 119311441764563) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (leaf 4407767)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026649) (leaf 138003542139035)) (.fork (leaf 138003407790235) (leaf 121510733455565)))))) (.fork (.fork (.fork (.fork (leaf 139103053766861) (.fork (leaf 139103053717709) (leaf 139103053652125))) (.fork (leaf 1183547452611514839355532492894) (.fork (leaf 4407775) (leaf 4563499)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 130307766132963))) (.fork (.fork (leaf 128108474425541) (leaf 128108608643239)) (.fork (leaf 1208302022488926717672722595944) (leaf 141303956250857))))) (.fork (.fork (.fork (leaf 4473321) (.fork (leaf 138004481728715) (leaf 130307900154029))) (.fork (.fork (leaf 139104396091565) (leaf 139104127393965)) (.fork (leaf 4530727) (leaf 136905641320661)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869))) (.fork (.fork (leaf 139104664330421) (leaf 141304224751861)) (.fork (leaf 136905775538391) (leaf 136905775440055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775308983) (.fork (leaf 141303956283609) (leaf 136905641107641))) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 139105067032699) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4522493))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751809) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1286173) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1695823) (leaf 1777753)) (.fork (leaf 1794139) (leaf 1810525))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 137998441078801) (leaf 138000991215671))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 11677319179))) (.fork (leaf 12080021515) (.fork (leaf 12886040640) (leaf 13690830859)))) (.fork (.fork (leaf 13825064971) (.fork (leaf 16912449547) (leaf 9866182672))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 112159850332176)) (.fork (leaf 116557896908816) (leaf 138548129792016)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 12886106176) (leaf 14228283476)) (.fork (leaf 16912638076) (leaf 11677319203)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (.fork (leaf 12886237248) (leaf 13690830883))) (.fork (leaf 13825064995) (.fork (leaf 16912449571) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 138550545711156))) (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 112162400469046) (leaf 113261912113206)))) (.fork (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 13087801408))) (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 117660629778496) (leaf 138551351017536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830915) (.fork (leaf 13825065027) (leaf 14227767363))) (.fork (leaf 16912449603) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (.fork (leaf 138552156323916) (leaf 116562057658446))) (.fork (.fork (leaf 117661569302606) (leaf 138552290541646)) (.fork (leaf 138552693194836) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 2236427) (.fork (leaf 2433035) (leaf 2433163))) (.fork (.fork (leaf 2482187) (leaf 2629643)) (.fork (leaf 2695179) (leaf 2891787)))) (.fork (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3285003))) (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3678219) (leaf 3678347)))))) (.fork (.fork (.fork (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 19932512272))) (.fork (.fork (leaf 21543125008) (leaf 23690608656)) (.fork (leaf 24764350480) (leaf 27448705040)))) (.fork (.fork (leaf 29327753232) (.fork (leaf 30133059600) (leaf 30938365968))) (.fork (.fork (leaf 2433171) (leaf 2629779)) (.fork (leaf 3022995) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3350675) (.fork (leaf 3580051) (leaf 3678355))) (.fork (.fork (leaf 2236451) (leaf 2433059)) (.fork (leaf 2433187) (leaf 2482211)))) (.fork (.fork (leaf 2629667) (.fork (leaf 2695203) (leaf 2891811))) (.fork (.fork (leaf 3022883) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3350691)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3776547))) (.fork (leaf 3776675) (.fork (leaf 18322145326) (leaf 19932758062)))) (.fork (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 24764596270))) (.fork (.fork (leaf 26912079918) (leaf 30133305390)) (.fork (leaf 30938611758) (leaf 34159837230))))) (.fork (.fork (.fork (leaf 19932807220) (.fork (leaf 22080290868) (leaf 23690903604))) (.fork (.fork (leaf 24764645428) (leaf 26106822708)) (.fork (leaf 26912129076) (leaf 27448999988)))) (.fork (.fork (leaf 30133354548) (.fork (leaf 30938660916) (leaf 18322210870))) (.fork (.fork (leaf 19932823606) (leaf 22080307254)) (.fork (leaf 24764661814) (leaf 26912145462)))))) (.fork (.fork (.fork (.fork (leaf 28925411382) (.fork (leaf 30133370934) (leaf 30938677302))) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 21543518272)))) (.fork (.fork (leaf 22080389184) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 28925493312) (leaf 29462364224))))) (.fork (.fork (.fork (leaf 30133452864) (.fork (leaf 30938759232) (leaf 33891549248))) (.fork (.fork (leaf 2236483) (leaf 2433091)) (.fork (leaf 2433219) (leaf 2482243)))) (.fork (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2744387))) (.fork (.fork (leaf 2891843) (leaf 3022915)) (.fork (leaf 3285059) (leaf 3285187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3350723) (.fork (leaf 3678275) (leaf 3678403))) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 4169795)))) (.fork (.fork (leaf 18322391116) (.fork (leaf 19933003852) (leaf 21543616588))) (.fork (.fork (leaf 22080487500) (leaf 23691100236)) (.fork (leaf 24764842060) (leaf 26912325708))))) (.fork (.fork (.fork (leaf 27449196620) (.fork (leaf 28925591628) (leaf 29328244812))) (.fork (.fork (leaf 30133551180) (leaf 33891647564)) (.fork (leaf 18322407502) (leaf 19933020238)))) (.fork (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 25570164814))) (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 28925608014) (leaf 29328261198)))))) (.fork (.fork (.fork (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 33891663950))) (.fork (.fork (leaf 34160099406) (leaf 19933069396)) (.fork (leaf 24764907604) (leaf 26912391252)))) (.fork (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 33891713108))) (.fork (.fork (leaf 19933085782) (leaf 24764923990)) (.fork (leaf 30133633110) (leaf 30938939478))))) (.fork (.fork (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20738703484))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22483533948) (leaf 23691493500)))) (.fork (.fork (leaf 24765235324) (.fork (leaf 26912718972) (leaf 27449589884))) (.fork (.fork (leaf 28925984892) (leaf 29328638076)) (.fork (leaf 30133944444) (leaf 30939250812)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,304679413665081591523086338,29856974738307892275596510602104836,29856945013238511299420266272559113,3644649027684030516660369002518,43567507215594198805125342282715165,42512821916204311943080085215842334,180786690887057399296261342489443831840,3763488851832612090560235606058,334986226631124635566015799560618381358,43567269502090665129625028923592755,233962301555033768375663631139632320565,3169205089899514502266808700982,145237708856,3644650234838908657026756775995,159524073467490538805740492614337564732,3644650234838908665822849798208,233962301564954213651349202958898171969,147387617346,146314006597,139865002054,146311647304,3644632100508856551023087980619,3169281252668872079474821173343,25962752021863400093065534578921578,24015492156778941549673108508282990,43162096766047774152942870219264220,24989711368122979023220606944547045,751328401830199965595201289394025873053751355124289766,43242750948432238402841872903016683,29856964834787577992554311409111276,29856964834787577560193353213317358,289792231345834419250932274953537065225,212690516010896621932307325074059301138,265862395022569459364472591800288678164,2911758290802637286683556647189,2341300877963929563555027474510490168103190,233962301564954213651421275946368667928,123846721735708021132394583007120639645743943815583559621463775444389287444551300954755354,289791500822561956476607493682885169435,34887794776707811614253449079099679,42594189297145527381072347183255841,35374632025900666463176820036079907,244591987919657472650655796081387278633,503904012494603901800459932071375161683821388149379850944785271946601670414634,41945152189828673927506035142103342,38133366589275718217158620500136240,334986226591504507170974256626002563377,2733473160643470340087429075254,180789044280397931634780901772284399928,3268289863133308068728265838905,291121134486348403863161126539186868538,496667006917271639586486745508332167442992014107777315692319172946107099812158,233962301564954213651421278145392120127,24503042583960572545713160042516800,4476666848432088471460024291649,904031575804392245143645056591249485087655456158093636,110356576607101797108096338200095887757124739273031,380176407275923842260080016913644009504578146004177227,493048504452146262254092825278037439154236301597516970859141293364187892060493,42837340469862738669863241236418899,43486615319706200879726026239840596,495762381543645860584332770239178561994547316863117921578816080489373356036441,499380884332311991691319363520700059114962003883919189205049129989620641337690,138791063899,138790015324,138790801757,138791850334,138791981407,138792112480,138793423201,138793685346,41944676733798531495709248820711779,41944914447302065171209562179834212,139867361637,139863953767,139865526632,139866050921,139867099498,42269195287456958222492404841288043,145239019884,145237840237,145237971310,145239282031,489430001339939377372513558945289173202162640066174780439853073945612529209712,489430001663480131147106231996515942033821614576715703232908243863940606759281,146312368500,146312434037,493048504128605508479500152226810670322577327086976048066086123445859814510966,140938350968,140938875257,140939399546,42593713841115384949275560861864315,142011306364,142012092797,142013141374,142014452095,42918232394773811676058716882440576,143087669633,143086883202,143085048195,143084982661,143085179270,143086752135,143087538568,144158790025,144159510922,144159576459,144160100748,144160362893,147384471950,147385389455,147386438032,147387093395,148457951636,148459917718,500285509705937770693473338789853664563406701128578583318552222446354385113495,150607008153,150605435290,507522515283270032907446525352896658804236075170181118571018321446848955715995,41864200768830801872999792976761244,42269848960903835281478738002481565,42594367514562262008261894023057822,43243404621879115461828206064210335,42269611266746657269405941041074592,44542112777886345611356556604084641,45191149885203199064922868645237154,130278948546192657973803832949946323363,44542132587345121000604190248210852,44217831937731452542039522345357733,44217990394058842542234905365320102,44867027501375695995801217406472615,25963197756440607443559670334099880,3216466349180911225566310334922413951699290202864205222440891861945328107938681257,37159692081219635016118158491750826,2931578632419250345192301826475,29856945013238511299420265466335660,2931520601028285667213412929965,29857420399139886651724736125899182,3169281252668908119266956415407,3169281252668872081673844429232,2733434475017242671953838477745,4437086614293784211702045217202,4437010451524426632295009489331,4437086614293820249297304687028,3763492480381300689683561189813,3644650234838872628229737812406,2674044787859293618926168248759,216680227991626147812073671582868935096,29856974740725743914825768683082169,3307889435804919377075756274106,3307908780684086572792720855483,2931567749578026538715247284668,2931509719957967308410813944253,3248480404358026903089242706366,3248480404358026903088705835455,3446574989898129970780940669376,5031297842006212819711761977793,3882421773157893877671758270914,3704061686203565761924177793475,215350837716757361802056450171237142980,3684259481425906158219733635525,4734189810446059357422129975750,4833208089955706870690890387911,3090043418600422826864724939208,2733473164185317266431576445385,4437086614293820240499064181194,3169281252668908119269104423371,3644650234838908665829293298124,3644650234838908665829292249549,3307908780684086572791647113678,3307908780684086572792722690511,2674006099871630507778622296528,2931567749577900431328611144145,2931567749578026538715784155602,2931567748397308810611199840723,3248480404358026903089244672468,3248480403177309174984658391509,3248480404357900795702069694934,41216362206317068411627154429088215,29856826167367962444069992995918296,28559851265248772635984480359682521,25962603507745050016945417319616986,3644649025913053013600563106267,36348613611995264012428742509990364,24015492156778941549673108507726301,36348613544294680262278551577203166,2931530272877618485211369181663,24015403004544226530929624579445216,24015492193046716318264766279848417,2341313509524280540927540774751361975095778,25962752096817538851015082238054883,1287202962678927056298359362745851655836206944544625124,4549711394572603867728902718383357571207631334,26611551472501989533895802172477927,354244615838900883189965544579389297129,2896650335649181557428597256690425469669866,265862476172014914599450145013847560683,36347989610424589072672802137444846,244588337076039802588253716277700891120,265862395022569459069324686621476655602,265862395022569459364706811967606886899,1481023850745307100354381416260042961981940,29856974723800339718363190670168565,34887794776707811614198458733531641,3479275619725248328983523385117586881175982587,244591987919657472651178308204752179708,212690516020836410021178806148493480445,212690516020761455292052988652118086142,5229160279842796974284063511039]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 322892574093397646652731477990170206226426795144552401184674772425053046395082369134552059144440863369010985458599986647340020792075491354741861765099234288920967813688712002302640649471174159210334905969576961880995756717498365546172136904955668772708073666184791765264732324324494444892658507186123728839784626393829441988758447923519727898117774974382057303789526124785722990083211611535004390553720520353157444693670687523685544854126204796789169388288107120863064095438741306679658767586069485020182288275965127875552618509347473417320530814123734712415174865589345550420353689624198662324886750846268197443935538125585564855271141127893740133519197541942156437148768219832914873735165406220437815546562633436482740213186547036990320875284992414471594274711958710008102573583691686090769563287519198480725648859092488965568063334979689862504446758647393680511366131706080303338803998114427528966307892932586033181008601875335677531681474595749112326928939154360708573948801782117436411596550115288654230947056363353307290383520061209278708016175243116481955257825658390458976354702672872322772123517105122429273706472915574866680287737988109980176132064495560823005576018862898692663054468703116174928141210561167931582101133244935749476360871606339987159867396431002741488178892433852024787826701918103218962911229756525070256770662418648950110828447491936214850201744182029715839601783353315785401618519258805472812075115935736523776185615276635254755144087182397860505017971063356832199453742653505415832014030347080873004437579591531732780620589298533917071119783153155464515410623482237861316988106611097356822512845397702579596811209514819014748995270849536646108790259457223633664870426814901659421591608488591516127989572460398890809260791417635349640128161465861794587068179803748068501502067691040723575797072852123932864446179245986424337133896952360579378833198553694638422679456355639443423523941263719474486464913931323380701150863547729810790061956000114963607831640186619319530936115759068595155734082286620856944032708793117492413281964522829616547536433061386735407900356419475398502610585808230548505577954533091039281744538783508984916702536138259629240741715707366163841002099462561094800535089846848392423451469605457088096551806580268319985944589176669039419669613069239248593294574872696313785066810971352530954318256020099372203241260653267117029948737023259519831546345762125856212028877109108068698786234773514243292497160732292270498798711395491520054763158889114974916064259918895251354468666379245318005975688465337921050959935270429042371314204728815502327675901088059725457832860238429316984392482527884472133702453148612214318620631252302895460474498536652031872264310126761893093658238587942125140299323926196951292256336154609446249735525589853116225853366426831171012973935983253443792555731886822560604373451883774755983218450020314807683577300572115130293819708140809890690301420334334695439208623035205972518509816989718557036833545226796887305287069967608381260381837630427315025938005044584736916924075648970871533060601115392984158651356722303791238715197077126430430777168599239485506288584299334274552362164937427570550020206962875537591725225124233104761033335851150651158545832374501442961334907947997720495283570967968981491348070709101446239142247406015948352147831505319499092796968756505380417014254188685528121768594044127985521009006215911708480893740586818748347606435651857333302829038548445507473199348770327772363699618880424116052119480986150194272372287042399739953341531346729976781264791446465868343918801386582006915256513205554055401531845390497818243776216067492641722443480642710474525388785275668143451431259482584444132151533377241258169209892059001867771190099098407133338719732314767478885049100582678132153246815968877130722715514520317931497197182316055703801478345321380429009437032545292270342843313707863377622245529954059486476851123918992482645462136709551096150)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [285799435537612702230394078295844393473,24015403015424558907461287151800838,233962301564917944991317059540984762889,41216391921715633288841700593537547,11280538137644487117459915507465246349910508161107757502991,1341090720299871455868478214488672755377476238050759185,233962301564951795799655930503409701395,233962301564954213651331188558778077716,212690516010896621932289288684243522069,32453905642403350847595833979310614,40891843652660117640549271938535960,265862476172013705378482625205320028697,180786690887019922300633359198328099356,5031294214637899650934769095200,353595011675925481313622101479824364065,34887794776707664004217072038154786,2931567749430452586125570871844,285803329839493228493781202322612228647,9024219817992744870435958954572464298066815942094332924464,36348613616830967308897256181633586,36348613544294680244259755021210163,25962752021863252519134941309997623,2931567750906282192812317610555,265862475864986437616253205729169936957,3248480403915305045320213467711,334986226591469448026535107444248154688,41964343434077515671559410883274785456876090745899158254309677809013166661,36348613544293647046401456796635720,265862476172014912385984982352971141706,22150193853620193253043289729536590,39593640672917150180254835660722768,99064255057,196739779833637423912041247776539152978,22150887110930790484679607487861333,2814859607507293618933214021940750292456022,271182714529760371142857923549102608984,446096283949101959950209627,271182714529760371142984030935738749533,4446986516095056019600655913568,26611551472501694385977413647635042,1030085803425866628615685378661,11683460271360928952060639893885544,24015403025094932410672598896251498,26694146862148764659643791775928941,1481023850745019859579198114362189515330159,52093929536524157817459,489446787128453305370287194624889145821102844688216570439820972434874090951284,496667006917271639586486745508332479675206188089430821143713224416452049932918,4009410570976783379435631074879811464678414862673975968920758409449798660366045815,489430001339939377372513558945289485434376814047828285891247125415957479330424,86177518201,233962301257902770029004739477327876731,196734181561770645089277897438253912700,25962752021863252501105148832289405,334986226591506924726925142144591860350,271182714559505990934601981783142306432,354245183993966258135752028319805182594,196739779833637423912077283177338770051,334986226591504507170451836862151266948,26449272401930184010181749831209605,2505891692298831159309897929351,7405832655303098032840251780702353120066379933179797803657,500285509705937770693473338789853976795620875110232088769946273916699335234187,289791500574969112473386972039515607695,289791500574969112473386983034631885456,446104400660633770826764945,29938074632308680851132003371258517,343615741612568149783125404800753406615,289791500535351403996074101564446773913,9024387452232821558911250618473614195940164889310489744030,4061285429605614306231580880254786270404416921965737649553697294660722479817069220,79197344421,1303850249045801231677106430577861397399660601766965425664819925363560985513651602563212087980,29856974740725743914825777273115309,7258713083013303670230472422430194903333420135508447859376,180791640716103037802978328794078909106,26611551483382321910427464744833715,233962301564917944400877120798183133876,42514099470324854455523781112042172,337644682622696886934710375181049500349,285803329829580036330057194135986016959,36348583901434321181318742463746753,25962752096817538851017280993006275,200727545634048443732645679314963468997,25962752096817538850997489246409415,3169205089899388377286107468489,24016086405474498940258565040116428,291121134486348403863161152928271241937,305742967166545125882749791263095395029,16415090826825700055800632573809323406120719062,25962752021862366931282223063634648,212690516020836410021160769758677701337,29856974723800044570458011318129370,196739779833647096794409754901029819100,353584951580955029456525739244800512736,24015095995414188626730668753359585,4152127990820226573958276153550868164364326363594021326639509989855971,305741506674584039602324779197553578728,1481004571746694988077252312197259619046121,350936555684355638941192705867319153387,29856964820279139559226904380084973,40891843652658051298895665718629104,29856974740725743986942745207378673,36348613611995264102518327780741874,41216391921714895004714603023602419,24014927634359919941346655232824053,354245183993957794326849152608494523127,180789044280397931634582743388680098553,24502874167286566609022247913329403,25962742176372263093370273354126076,35537247862103076625400500556862206,25962752079892577412450068075025151,180786690887050145888953636101090939651,37321971167507476194809173950993157,271182714549567412066571908728794911495,36348583901434320983125169118155529,351586159847331051444157930458828608266,25962742176372263003291684005384971,353583896776796470836774495817057768205,305742966938749651101484358611524522768,354245183993957793293813470082250150674,359053624936848659371365141,233962301564917944991317048532981879576,2703702151933648721566110946073,167502038204720104756529083238304879387,25962752021862366931282220647486237,29856964820279730161315023364264735,233962301555033768375573541551139197728,29856964820279139865504664390112043,244588255807733968366455883928969974572,36347989616469513300632327317918511,29857420400348812579478538015904560,1916619174420104918230672060990983731188529,355545398159292526414009607528993779746819220296527878269230242436462973063986,24015403025095965428340726094664500,23853846944154740722340333189534518,271179956122054274515806374113321947960,233962301555033768375663628940072194873,289791906470754029510015972627910890298,413071664836893465239745590205455845306099380909795061140823511868,36348613544294975410161736666747710,289791500822568000662839593871653606209,233962301564954213651349202946281673538,116933333969600480352173641170382078465030152786755,289792230989302851790598324310127547205,25962603507745050016945417319387979,413071664836833597382487843103588402932562459639299782555100025684,119857585710319015125355296985217002404918193132374,26611551471292768566362782057075553,24015492156780269859370401106793319,124843250391354032689911922063947501424172115037298172201931370619413135897481791909499818,30994037522090575153807239197201324,244588255807697696016498381453689918381,1022715907205972237606445517523654987391483035459537979504563639581497775361152967773954085830,124843250391354032689911922065755404812660118826227976992936642691390204609944751966360519,271182714549567412066698020513477563337,1043087263133648230203017703171231849151707284411175424135557645807420682417017116070194025453,413071664836833597382487843104918442383208398936832564525142414322,1329342035654607427880590263026548030467379984987301222469631546700318424929968984816564657024797658641318013705608953142539012619851586963870719]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 448984328755485191431761283408544019183893413392684885607930154327668499563999003810577700393687108337781465667343746270961336632042141887585826850672535267683425244001649892803364460699385717471179104063638125035539036923368778449929639270188453598948026026265505492045722496551706132576084277382266194653297321351110746598995834396221200254842161680474746710421363955690654942292904297843286364200366523649221623227850266712656963235766100160385495241662941477457432499988950919143699264858982061363912361857022756448769899371764150611747659965584712448526471189590849681125509572797879437420009693265197842861385400336868500097071861795119520027882566261367801364855044656423117274847638240355101688703600440215240439056170927689257207160697627996360979069802070699947819700043376542928937829812951605878080317795030783216047342565867745895027817099030262814485935077498130337807956357011968051638575429580119399115152449923536075558516576619232980439660925368697261482409767788203773437721104071295046267363250662604526339610630676143041245060621331821288110379027091884551301222849474866426728732741947298864298135040917044897698630567545621294205525641465013021490587641601449313408995249411564042071345482402534820235270771792609163926228110324817151589187194601974359348602406882669965564868610067857068235049587894466824924312936006405441694269538422865774505426282089137299267473236287804139254998351921205056303789565606574439638177009824875892763640218145093281447133470058065415008184010676751827555455071660568705829831298101355483996460960593776866274419518928919590109559234932892707127154723417569833058208751145373605692747185056354781257877374655756531345921315678325849679174815121132096381587796756511469804025414797237493596254555739047245111582400532612700897151727218433670718344031428301790652733786178862264099379335281356646000218436162771838229394716346059455799564031875493976866494402493358156559617697502134023292533583469857422361007751039959122418177286269914976756984108711893429466721517632039091645914470169249405509600513200824814155223614282638449341072014056265585662740694569713167043006571030834048545024402953745735821593005217899273973949611413243924579060560460754504224251798882930703580746411018462691354441314977189865318220466612338995807897398550994630393938641436868195949153373740027579455141597508402568092584324450632962690631917125349544383375417109347134727488020926351161771528958617006574729991565802995742849213995791986295799448293562119134225520836459721317907719304453153415223623994931656558629193538538514321578481026498544303842713932485926086248774752475788718218241496354936435691080120063680262414928599097627445094329565326526574277761039235068122339704067484300772418935655277102624788423524603150354875953232695915080505677467054889049272798124010963039040803844880489085670074702873235350086647345347271065579099285343871250201178684058089550867842475099264414087375165511276771403108710686743351752630094117482434214754254533198174445205061230652283825498215104580669124272065932689393302735855557929587855644090832319188177723332357207994002022257883703490926150017319581393555990081825154746121240623427531760884240213371586406417664333537669991189547840738498029965050270889531926224517187708004640291954137377045744665243288580342397156113984444749987457943888903300527492414714745786965961789130619969250173587281650620566872571212310882399519284981764982923503367318930391193461151862099031179377785384794405013426182349948162124039680)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [34888101777375073651259213396513826,15239654588788334068592763923821716482442885136388937036368575515065080065610569847860,271180036974392908297564157524103140405,33103021987555305858152680596968503,25962762000337853134059480454009915,35537218121317955232211248051065917,4009410573296053249498217576825697152896171146650562432426804274205731615929570380,18423931273075751183816136507165299945589986377031974213722160028890412054749938980433639287067727,2814859607507362968965365026380577339708496,271180037271470711399096540311254209618,29856974740725743986883362989511770,233962301564954213651421278147269629019,1617187314100421711602292739738984920487087,5449914955608352155508214438825201246366435001383093450274101230512293690851045116058071463764217451667100861,199140794345482287699605245233434311203093951681728,81210128004036599745889331166859316648450584382302153501135095320346717545711418718057760982927774947,271182714549567408672370972777689912553,1030351761584049911440402912705363713282640382387542308728547538219432207835998928041110180991303682200810,54455112777958980424939,1426203646406363384273394832620,21905774902143333542426947486848237,23853123972658047252902510973785326,21905457970150020451226353882207471,36672854840491326993900825301062896,29856964834787577560206547352065266,4437086614293694133112160031987,24016086405474351366305971874010356,3169281252668745956693143196917,2931508511770089520916028691702,23853846944154740722340325673243895,3169280050826692261144004302072,36672854840491326993900826643240185,5159836853209985630387390551290,25962752096817538851015081432749307,5199430377267353556949168985340,5110298694438806177156432041213,5437272044353652465894066197758,32453905642403350847595833983243519,5516497788721093635854842369280,5437269626206829298261298418945,5397684562711358952885683885314,5159816296010221388152397010179,5278658539781617894542712935684,22068687852418981315028874801878277,22150193853620045643061903034160390,305742966998171982208312261200453178631,29856974740725743968868964479964424,24015403025097441167866622859056393,180786690887050145741343654714395563277,2003795266946496588842850655980383863051534,14274088619335996136739946431877354068587582735,1101589333251067489066889283128880160270989255961515280,163707363317855402327695093332853109212567240611089,41964343434077515671559410883274785456875522759202093493273469692433208596,1303850249045801231677106430577861397399660601766965414775119569895637696749212261216489149717,330041766593454182076880150,26773830569670458128924066040616215,110355506171332270396355566094703185279812358083864,6669938462343471475432667843990904493600036108279608349977,81210128004036599745830045617169810756393716037977705292314221088197909576923216435045709460552127779,1053717844979177208324426795761812552790788022872184105,889048991724709349664006587781726669573771373721490743,44542112798441774127815972010235310,21905774932368840270103697900541360,665273368609067826612177070637615123487707160422517045723476984881655222617072566089742322627824744240627,3169280043742926342063968490997,2221506863867792269269239825649769678378486,29856964820279139559257695537501687,665273368609067825117111136517728846229426173814791649984053094331761578063069130206398742554188697409017,9122302508223488203471875120851914715905522869977569596927]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5275102235836430026725034532604774915605196636593451034234594871449775200260582421251122896283866429475490988979924008212878423245214369077195283410394528279632620102561215056323826009231669873500853548428740951789476175894731600798813520132227781853745973264109741472061820269883205214002132420528897053008776355447483031501328875669264843230570880338510699355270099999530516937536832208289161465072784700595819854041075119676204798859987769278876603196427102817640942543870309313446903477467195995362532175079074679453087650433965795043124774942999520508826243278183590621935836086521902913781965041810080223464765832998961050032339447162016890273833301313381700325752349418122209918804074294716494548819400659976534920890785418648024728132459329829492779292478141841035302273111152806818870054680309262778994075119868392062538111214814307709011223523745944606899810518028490584070438306392919769314120909468088065478327400296506724502893293364237805585749899663774842702238153465485963638751295987993718319735980082294886852633151015420889494594716391230062598741174564296139744859311073050994247609347400361778680364467181582851394313519684726820460935038079482274818854445627429207575643471100787731032064377910183164344761501667789143286585135962111236135786453848301152957132378478647431919136794502122570173001139597507693049981236425397180334117432718579993386527052318191785149934971439002174925928295084768404011928315287255381401370015074576464403386993187883226358094596939017180298216620462709346146549263098190539798314947996637799449350005406472361584411602017527331144822740461782735461708769759978157631273447867927519283726797278823951420070702667934308731044192433594093328482532837432916752135367118108057344525138038257232763825221062362742518774597948863196956175039372578445686996287899016344716342177097457031759596132620618542456334803163220709228910423935700334037218724533638193543625089132005231179768777679308880451296982627183273474679263161988973693232810831864528275330909207866781503826052676259657899587603229208519851625844874671751733287369511151330712717295388588131394891790474964752190136148997758246944628148117893025279786564310293620406234303596699502893149901447024892484426412317558394504711015980828406793837655684616266896673235061124145983450527976727389126344859223117593702929877967877587818045645412410672522418284277502136680285952569330582671493532052702896553880520430001463912900706330342129035032025285059989921317931501965306493806204574331438408042765049477285456664063907989881794805567517291398713196189276583449650508103186981494027899877207999767638469717122775666229785366563663815376783212496955763549263577592600318252600999514851621570433834287083717860184373731627069997796080956996701406826703422970722531187256277947573178668258089496674131180092585033109440515496597028580826548512728139088391689821860848206964225857842627221529191025563166044276505090531043198814943413769618765602155275940867265735697508535289780396650745533889938747957965863369900493431098577843589695078611214101559379830084120063440915968557764)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [81210128004036599928244271318068252378870502981264287808041624131061428542123115977751737370121705220,24989711405600417246976269611570951,388070205934956382462777098,33103021952493062383989320865027852,26611551472500956498200064340236045,8458985139787426164254946790145551272039617221888700804902944670463719606343665327525199204124099274290075523,233962301564951795799818077685403883399,244591987919674398055284646012853327753,44542281187300008354639158848952217,655127649021323355499276581522344877844721661083814778172316892329074319533773203266913846626633586420219204457306087,69296006265138595137662079615878404436171819000627077184629008488021036182018271843023592785901360069036050847724,9248419061760770625654549316713339785488741250293988160854730854290247098232993087096981216721676602798512127]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 24087654196402045476369886951481958891422272586227913048023959091983116854994912254690207758868180182556539050732290302411657362852284053171110794584932385942454677593577985211952137626009256777975943680148415842842453797935509748450221789421284565208097946851177915103285969168430865173278289087109059943580278691598749127635170995929262158800055320451093689225740123244534854886074476150681454810885950435492253131292075908512165568119819257801218879525295338512568306112020716419458057524644559447875982087888539421275682508011006358015797324825884454265540981942171911611655731803372278794606204567338116702130182042270851686431621896365452401568744978988537008509142714437665617097825758947843971659542587720418264088146947157580700897077563502001829767182460489423905996385767832539796971836743283321939226281751158071593401436941409423001579502837380080920970758583702112352665368335344332890727598264850386852789148448411092033887516351165710009897656728839887808516038934910920578908233410645328988778444235613425568302695425342784403511609144456843924925719005147482571018735605975945925495766330545267569422640702077456086403198085297779816719479822699553673431938293172154293963119547149584502674159629540529754032685086223227609833552246124844762030350934183718045367438305440741122721137681351976979311458688950174156021263517397156057583274926426614430216920165617289408730965848503436203658781928451612791240895013911629548208768493426236664568062421634901473540554493634155764639923389879626738453023795840665931814730907144371306192746096900626180536835427717552940174362044452776559736744092409664070797065001831192648442052515214884041073019168778169692160189238813034118195705698078550945649702974892504282423941352079284378337439236380059530936717828016726740101182010156449060234438333339203026529574158864881109423377512785343720839458227138348179815162182263259432034046173000637826303358249864226820657633094599984592552990461387029547361904993219973217936819100435714798730892664006061017741624863134383867241877320414192465404190096882090944967215256236454941414486545671139222844165422176763298279242703700030993186002049767522915309264964682542417825238400660073881652804861111389317288230281794863562753596946645431821798288957275404491386513818526329430022563072203415875860023447782863210916832179118610771125796637183190664131482820887829616572365066790873668110020917526923411297551095191469132510320514341281738747135238709657474015049018295122432646976980026279708608482820915260885540822121989653569854177216613397259840167862396449248694068872334232339891373168928767464577070257459874214917161040056141774768443395250107054368506510011956347750925318120323747366681797467907935449265730097694222049141442856092410339106470020738148425289579032755040797476264)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [271180036964461581656322210144965105699,1481023850745307120910843076508166069164069,194750936535881156862761511874672274102826211317801,138898966002729988113624793336604934038795783729234466453239576088924428447093130623869852691862755383,1022715907206009320023023768035241193804731859126087973924506694780059249130799507595660990520,1032590959446707295440063419942756688507946180848495669475229343580166315944185738212346209361087132964921,18057427758222232455443065084033704173664333089236374235758828130206219976849506799564093827848252,758627621114130165119081251082596710684200215695189662604346038336,81851808445351957615506861563587692987813190441031,417059945849762021647359954943144696751875281170149933196335971510009243375698,1607519174429357925552957413494254551354170975744792751,306413665590074027039711190466626328759,124843250391325987857642146440871841397031304999579166200246223415057054801304273052342460,334986226631124635565961692585094027456,20561984040458467506681897055743414843471927528,1032590959446707295441277684343939364262627194293523260968821552749621839211993909528973872903266616056045,212690516020814649356227553649929001211,212690516020814654078954333288272795911,1022715907206038953751611549315939450103344490941342297060725035017380501385191108549382609167,8458985139787426164244999536171062792257108600066831102363874258325426696398848123738530821694794474878769600,8458985139787426164244999536171062792257108600066831102363874258325426696399091542387305175161686393792600525,8458985139787426164244999536171062792257108600066831102363874258325426696398848123751829005710555395800537567,1022715907206098259207483685784839253423407986376626334673952852218153898425920070134054099424,1030865047275641329068240142650681447661180252079806999869250915771761401134436286612126144993,1030865047275641329063160282094853742562505988303108135960975469411857042519214802019897416162,125838018466276571142002297444147612669184669831154853966646229943793372887120109872716259,1030351214704566157879933649097587615394102035077987138578542925265014381859664853766229401875014507141604,124843250391325987857642139857246674067948146104160473878503040881591389273202026822605285,109370914327862427725320792003722722462826085257671346237325925314778341524018567998724621554923182566,16955427962669499420332313156159658064018119567036529466971094419301705876651695755483302020094439,109370914327862427725320792003722722462824277354282858233536995509987336251946590930012158594597886440,8444846467282053560185985117596456982776509686791241399143288603281967378848477511816832155228649,109370914327862427725320792003722722462824277354282858233536995509987336251946590930012158594597886442,609279203175090052064574503974694047596950457996189436306221080897552414362604587803415451296870292363755,14986314913929910438106307798107189402762379250313517973119570138349840581960110499249504433314284,1030351761584049911440767170543300631340506148143491612941884286978447584191206600788985617062654468266477,1030351214704566157879933641686893904205865527969444098022516822655735363258668755240944025368574210185710,671103149589571037823192797981327785928426709491629580204378098423713120469995457353619567971417802364174077320600047,895966530173849007925888636497378596448947398450679219066263274137284688233101196575618954478987226749424,567672883324008649946284035788391544188442138240991045027344099857577347784866714721117934613763535164482256157907441,38095882323479215490934502891863286747555866121591190886640864534896528889398567882115731389135603386251822540798604899097087]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 50680551722899843119646990737717702271029160814756175817093900768743907626238292505775930069251098651831938617529861651394569100775159504885531101959582415949965457037335250445536510753402981528361704129327556057934491307675309307648619983147853418823834094841465292285007195529523845240575292013422024369885532600820646656392824708025899084406182855981881699184262235994362835278345256874325313211639313449712954249125336378829525015583482604978506504651387410158227971022027653710345277834512147618494332900026594463724932548144478932390326397169142136445215720174985173994346954823492932270710749023085788540563490890514968413014122595288180630841589642408421613013603323855554023021557860835185220674371617475569759302165215291828444821799271332414472365275351392832630871736867923219070269518497700138557556313671101931015696421004153723513770394494514145090420871478806669446329319132825302561311603230783392349889395137658962235152967863759845933965314306359176077679394962029870386501691838796135970396831412186479425547135044700683480194926313743292506486963165132701665895942144763963330801006121761464071002942655309684464894375414091326170649775575917900011207358995973005852667989920755298832954805439440568389761689376455478830892594099378542342870358380259667149541007319540649786516571087118515438508449510807709034130348587581910986022661939357962355339340024445417886289806873009337710056709494951532981221217294270842046645796038916597066853958867306707676706512102963988076924746649174643651965578629344188796961874719769135423812667933886085012085501481949801749909546883081072363959489990038000931359929893448661386420866061384575829845686424226350707460203422172768247579908999822766063294296771477188758365937024195429385980942284167501099724791983279652624785493724074647981054165690962622463069230440156018387528852843200775691398425334705825873475012327261190552701030393517374813901680939171205331975301652169577328653150696924289476449283747144903074587839061088300103250845979141578304762066344731509793101819018926392242203570702888443163240549007177153450482380521732214345640554963673146514056005727105139844693086798088987225735407283655458790040636783064172753489733725865114383216889520047763141574686652399288531408610496608029802819475901127285130877032557447464449863828831844896121810107361891330962309624795747088226630617033575772347531407190810828946513552277991603578759607658845419649612374933394932931933930763158455392461107498572923813580787106409017549364833562353807600648202387791088358494338331015204697972251923639794083861757307691640593279225878462408451482311942424179917896788503244144745069495054356598333507418870063011348377330672130741414787098754351333998154843500137565819169548768439205128465862170925344372914922027313263618911202266596446275795548214550820770103058108473237616318179436727419850649893851039691672937191344175882613163729962510796546801739596742842247700401)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1481004574424230585977202699803093511707146,9048371541767018642498961886928035963296181382348410034705,1481004571746467187767210688394810408147474,4437010450491282843585693620759,10073608165444336339211917417315590832679120337966476650847625997453579486463519471432375726666420315593218584,1595471651057511637145781069908116348316134054427728420,24015403004543193477223899436587558,116933333969616434252208668891460359412122296523313,343610791872621556206735088097146542643,29856974723800044570458016686971447,29856974723800044570458011318131256,26773998929515800940641452321511993,42918816797990187052442295294532155,5492981875631697300316145541745626487913140327477758466702,334986226591504511303081021705903938210,24015403003334267657609265698478838,101247788222589927490035047334935830264785653693106221386996648,33103358707245695955364507380620201,116933333969617100732574493059120497116948065426346,54642514316585814388750297074873517643594152512494542488968108,27099032460184465602060925615184817,38032207403253327208017701680348797465418828650094314388900372477158915916135378277385755537895231597577081297843,37731557227563739065396281227540327975817213291078836867932093689854358381854778535527802009446005341886817082292,38032207403253327207993256750641754790894370778330816196462936162031221378768640943624129232618994095846957620149,16458891953818143569227199245614054489710500796,309096916808215590259444798483871091641460095418830152456464344783115586512719104499144467176978209645216156711230397,40288013329350044785598,1481023850745307100354381416260042961984447,37731557227563739065396281226143938365988375557310656348506562387426470775976875404958387270889150315258815028160,44715231907040337173441,190364379786527528689797573576860951731489330011074,1353055303008051119527581020855715185626376378377837508,446104105512724192085253062,134831242885678234715287371766528706132179909974989,8028965252844396828686961705637884020487134162,37970849813664483375029323817425876,45191149905757299415808976963673045,30912432514701915903723224967977943,27098557114181036642074975015214040,26611551468874179039356176816118745,271180037053621070811828468729099590619,29856964834787577992554310602890204,1101580559825538052688241634962391515993273435930794975,289791500822561956476607513468725763040,10740632774292898974253094747830360768736470228404818877411,555406625929409567760572181243700776639460,25962742176372263093368073793870821,29938094473203659080596152629402599,81210061246282642200762071036319803087890175720575437258729913640528082221291177975991336300336749544,2941500292524776632087035255786,2341300877963998888197227455792690379529195,1104537541719606767881145787784713431365877260693380083,981873343343195391365202683247532067674426118112386037,539790583001399236520999231484900699464596485264178723111259184118,6694332663857071233732945315622353086419219979769395387388,2373951369676212305604988639130021212593149,45168384926020147758801130853914967305920196496777722487509957999869598719]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 184046387688342688053622370699569886617533105028447636803820678326573366232476691547361750504515851113816373942630700669339089375679218436881350851508096020679935803783005723591424968966985109597612637965178807340997491367932204443117630397932803545789481364286697933771210697525121070379916448373804497029789346716905614077837390412935668495678695794473556236792991520912179543372450963669770042626791709560204953431934506446792932038619565028739819851562494502891028812489166625697849159340022855619239694081224142128673903070040510341974879018861806651381432698991617786124132646373792067036090681598791570066979792395956535039914573573279106789082441081956860387081453469656503873986768575557111446568944485603393156516489861309973730894938029394061235584705157028473636271943571092640802077173318185813131886057769560132541832965311541698788463387961235585344663854699959783937943536489752538557999327762188417290674776805206763196325867058597676723355559368906448796402255311222944764859540982789688328137534140242050649494489661768961070470274111563532083142156868766057683817490228740815020350970635653916647794935756827660038752572396571859734731327347347891080249725730695669728033429945929596683202717895313492228748768633405668118981326406227367527186942808914938114346934517818161323167988873355628425032157512407193440194194782392144725628474235982496305108647475383903679195753598151503345442363965155985068279862308977693726570375350568508800208977398654724288859058978033082609289648076854374334744393919245769419125033009964528679364893495791708961978303689986927086011837264719204732518158050347043470238109623205336436069863705568695743696053982664316144888920362597313317617049731111980503341453647966780203607770245490225890486903564887450630549180280534695797191042956763801142120773367527782145981351742180352359545210606335405347445087046685701673677290294669034255669419284022655133987785618590271495342186238554020117221597257850587545367193802066174258743538581932465693253798558134989835185644484631715834563244348341294206345509234086867965275958493545409732552609174323268309423101470531064721104552333694394057962867864740868642861153563363457810080972815307868443099174262416058509725419490381941656701582219418121563976525816609882110655865640974371858622748647763991536274452618901918603856342824774896036198241687120382107555848370917959516607359186986792470812057760628169040003120776220199529095786104247043307068308674183054373133173460420552207408510888632239156929388176421417093927389824406169002295623040451843514514955105546687882913738628356601257440448700670587579005137258134450475655177522551245932052981005270121478751501915765524269897733002590207743935621453473689791499611399242429209409370036179910421629772189322925085079210265123102402175884786074108002000651236176963044895325236560150180561478871649828566408135754508150909119617661668193662603132440537869878316465813580849040154590696979089479375486921424588175853827677586681853115470316536621514581121830862927739854767696933133372352217711604784796164324)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [15578613941691196005921510479272962,738881566426275692613221560998888856549775526071396278602256653319,70348153342220452037868955147146403920897674002173140865514435029515722398665811521037174440927176754277247982606,446099678294150901181553683,2009142084206316353665429595411869469875220,40891873363216485354799449295821845,29856974723800044570458011317345302,29856974723800044138097053927775255,670530014115197424354998235076370420887823516978191384,16458891953818143886143477998843836195359792153,23773307682602680281098817367513705334549093402,134470283181828375572295092440116865273462933462046,4549891071638355204385110300131858758770990111,673061384133427450927022793696594836350466091446053084068312292388,16458891953820091007365321505732923084446473253,2009142084206554078047524597867788462300198,4549891071638355204385111628441567045143862312,119640905452436157926827781646113872937,14901702350301370049709349119247742597806321398396686368667587736670444062351448745660409226761656687614274704753027575203079264982375467,271844407573464186166708255270979116077,3327626751977419584800528246335887882179719613272782588489863684343798770040577077,1571507407818058105085891785430910094468606998528302136,370205900027974678770231356408006351929,223313251141197193105082661317028342763514957025946020432002048259624660520567896783199293,28641258184099325020342727899388993,36429148956981105958248067685850180,122767825017158375762087534996488610242235372563351781705543882996264905477421745900789588580708228166,3654609367805812279365150907467,27098557114181479363932744042617933,27098388731364037204317985048861774,334986226591504507170974276417211866192,6794624082068899688024753666735433501049681592151480514940812948937819,7486537238095274903052276855664959875600198943460745145460109889930617662745060625877751400397321931145878627,2373975297808347677849115158994580443405413,5538024655782653681329203941807408679498975171228197486190379622932129397566482945928297400850587708745887474911256091751,233962301564917944548541147577282632809,3248480404210452950499029425259,233962301555014424086594065402703125612,244591987771101040273813890228576230512,33103358709663842742498945082858609,29856964820279729855037263354240129,244591987919674398055266631612733234422,13070103765463135331502226614322835946057890073998031691004,26611551472500956498200073198607675,507522515283270032907446525352896971036450249151834624022412372917193905839421,34014232581430224704227184467300789311895176580790015770123477133159406910,289791500535351403258168309819045748032,26611551471292030678585439728966977,244591987919674398055284646012853329218,233962301555033768375591555938642795865,244588255807718248788593613465470672225,58861759635148802806123765577677272310071588816921656580005631363255475636,125340695229855018733783480111712032243423174555636905814684982565143980381153847765212606,29856964820278696837386727805328832,5405879072152435118815502844031277665613579921298563881855837879442882,941986671073048572063879070445656477572549,134831242885694185532614019599237824513959914479046,2341300877963998888197227509835885907975634,180786690887019920381739585985157635540,1916619174338678153654750272523950046879189,37731557207405214464415110272997281611655142523134131663707502797522603452972325292555213437211460910616814919126,4605902979419581843800672640746738477985246890031021931604919775088208429317910772598471738773009898154335703,37731557207405214464415110272997281611655142523134131663707502797522603452967008137143540821865209582324382014936,562244016042429424292074296966154599363433458255739966918857908148219167421703652569016970065100899720665,68633302739554373082528600703876293867606623322233882680524646990749410055946623208480068771439025626,562244016042429424292074296966154599363433458255739966918857908148219167421703652569016970080496746864091,24957394943773024586767429443903450053837838097676569146794808824248190395314195756374326195982926051915202865845400684830172,37731557207405214464415110272997281611655142523134131663707502797522603452978307386463526337956176368155058347485,4605902979419581843800672640746738477985246890031021931604919775088208429318641018577201859172925878472646110,37731557207405214464415110272997281611655142523134131663707502797522603452971660678557320979275009007086674746847,4605902979419581843800672640746738477985246890031021931604919775088208429317261735491154885319443585307876832,4605902979419581843800672640746738477985246890031021931604919775088208429317829642960055508741806825421250017,4605902979419581843800672640746738477985246890031021808999283983550211418854631400680371822005231087278726627,4605902979419581843800672640746738477985246890031021931604919775088208429317829642960056836943408932212284900,562244016042429424292074296966154599363433458255739966918857908148219168151949631299432517886262986776037,37731557207405214464415110272997281611655142523134131663707502797522603452972325292555213435883259308511902932454,24957394943773024586767429443903450053837838097676569146794798950216461099673663555011396066639724382339352810802501998714343,6752622169490812959606548790066310108304464248125629946303104507978167209075095380638348484900530064959053288,37731557207405214464415110272997281611655142523134131663707502797522603452980965842464999690016104875093527731689,26444770873551083934406995587785697170580294322394105945676360339936510595160033697652509275712951557786501997641373975682538,3712319154534157658108902646010291063063673209268140267083240503789644102702554566734870539401516823275514681894922984939,37731557207405214464415110272997281611655142523134131663707502797522603452972325211425575022604779214827809775084,394057793521152197337254816111709135332409047847177600811146641545254740318425084420717770254201058180718737513094637,30411318513943819535228130476116304388617610930324605067945906208049149857743606282141896245251857879707031470203098997300718,16719109746753864733312810611791010008183636819923533011200102322850879992482543658907992327922256316995577050885696687626127831468187132,562244016042429424292074296966154599363433458255739966918857908148219168151949631299432716064438068813310,1022715907205890732640382207253533859992253827172026548978209060317708010745617164289433509375]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 80511462011120926308447095087107442446264323496588935384487867160452869097301579080733906884417645053422064382357948795415977649511952067890120148466456189856266590442715521208212856666999801355348521053681907582131506024977914185116268441302153188119041304768078373539961479607356471364498089957576154513791796613102088741975780574091109838924623627806546723149687076467850629685908339261712627367737781782944363364960269571118233440565279846103387151957321242113745196985610253551188680813237410323252950026188127942067086527263151337773534831669032975892381061999129177574167328990660554395580193411067919353591095114352753603485742474440543106808247387878475812522709609861225825819343610675512407660422027180396074032344431498687523705333118163601754218553940363084117485497902732923532701594428976860016993018238510666084584518654221499428081640220279812860154864678351820766990949054574567924945496801102943867076665473768783031510860451877935215407441278158807299774757688314813324186561859197193912896878553240890020110404774800300397625967331022743208824881758297091436990347979758074245239771851534406202642925210606361633448145084805235827775931935017862840361201148744101776218407324222703841283671759664458547790348275723953573573828942999877740147719742476340708389520536335177837053031151552915608440343329135607620832957420237701555769723005830127502853847235486379436424296167983096433548214115172539049830081058787586808904533860063333016785454184029840873161059375302713821007826558017194752550422666374255599534019994421216291050998649704686129150982738027196666691060731737537664922717835490026431845187250859455267329330842810975744789377395314621137580209823007847825748269013473588340535461835228186687108584383600334308331325849506438702871085412424902789105624577880253675794614549879746996078523509737794449409559068300047551320616428177935812648682764407137245924415492071123437516607284859785491364849960470941627856474078495065537389551013952738824582675429682440160400238092268612011257209303495482338761153110212197085053037671306461413434427073107610794672255297949187318526522526951297093862804683531809847750673911129866891480630256664087058935964862058851831137756634419066498467460124491019417308621209155602838208217496244099014737321861153534580227517017458521467467002993138867472607941234858782572889861433146993849080444787603407834725548522115618859785727778036452511033888001759489156409195330255069705678501454289150119713625342556378240272045290617269348569893322940586844404859835416455592148705655346904189011567913009241634335506958890353370653080377442944125117574001700304107497279064740223177889683383200467827763071488425800306721839723484858091983581092893264671671965067304010605097054915037384026145932816000628173934921956216589753224189838503336910243909956717032580553399078469715365716037343299424535149894860920797926669884522204737892673130717500771223134801179387096296896026347910891151242775375354727003931087206744004712539482524778447616011628707824570685769627362425902054714985025106090736813153701269286655982351397228674910824639987645873539590380987068335429109670744891591686875886149162256086192477538360895714355831831341224372340359947957033265063456665735298920081666654046794695339213441361433463802)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [29856974740725743986936139547647490,16955419813529429817960617901481469716796806804435146937309616030189910019526520562600604222987779,8000285416589311692721206915702209856634730148330834623949918459507809112114446873662371177878599709021543960,1022715908238259683820492459414457960018723924787419794129988056822160195515159476341512969753,25962752060549764136460023461879322,2923872924840597328651607569360796778831390,233962301535207383162880075824964312607,1047161335086317192423788326932623778093276312953377729755025279296214727850011402543445417504,334986307721145343909444280301251206691,40891873363220765035453339414568529,68633302739554373082528600703876469113842781573280244844260827553477224906874837002789585868944416355,11403663430574654407007504333702891269519875118687379415263412794290242161801543658745067508309595373337385287662056907124658414184144487,4446917597287732660918953352808,68633302739554373082528600703876293867606623322233882680524646990749410085657184151329179972365557354,66263461247825412300395,124843250487711143449302327311893518446718740023100769115312487167671787684546205500677756,656357160199324291669892925481881763058404878668238807025840023968106864950224360258423309137930469874099347792174753,4605902979419581843800672640746738477985246890031021931604919775088208429317910772598470115297390830012178083,1022715908480996917431558168043888887206258783422292683926378210415728936017345800609986616996,37731557207405214464415110272997281611655142523134131663707502797522603452972325860462682338129905056255676882606,23775039039284356883256604576380819632480689844,659897347674857802589783040236136032310604204520984445161523420855,40888035183906308412943878901549525722794442887142015279257661433489508465008476659917520583778048593959994891960,40888035183906308412943878901549525722794442887142015279257661433489508465008476659937338504738991210020953235129,4991215232410438038689438342474307339208306016496828037018757499205262263794980061025087961886968820088807098,7339757815184271266595828840061019163624045901228599296596157798024543295727310674895125299197959847047962299,7339757815184271266595828840061019163624045901228599296596157798024543295727310674895125299197959847047962300,244591987909753951451235324908560359101,334954784226560478518836255961493714721132076131467389167678762463146053345349442792210929991070796047306661703032510,492562809012138395369120599466440903642049439260330586039600343841471602007751518472845586889159678669880938125696703,334954784226560478518836255961493714721132076131467389167678762463146053345349442792210929985024838711602614703857344,334954784226560478518836255961493714721132076131467389167678762463146053345349442792210929991070796047311060823285441,492562809012138395368052593719799084963762435873339074259437113962711584468426673202056357921658753010753162157596354,334954784226560478518836255961493714721132076131467389167678762463146053479170264152519120099770561834033846471990979,40888035183906308412943878901549525722794442887142015279257661433489508465008476659917514538853802611236722024133,40888035183906308412943878901549525722794442887142015279257691365774550067682510568472864094130766247491425902278,33184131783868959159153752777825991,289791906470745566143690815281185595080,29856964820279729855037263085739721,233962301555014423053558382876458524362,334954784226560478518836255961493714721132076131467389167678762463146053345349442792210929991070796047306661434597067,40891843652655542505694842486267596,454392115509381243631057096265054044067780035795065774379897026844765897465200377744425804642929382562976501489311437,45191318283739038639238790670098126,55317866124721730621291736453924939976091283697906892731035059797727465429150509425291838157149445589560490827472,3228121444525278800586791453587121236643102334276624260946821330558656078510746300982972323665713258981976856926150041297,3479275619725248328994404160306048305324990164,44045386042591452881501740664158226106011508268269721860135303825698304405051295311830070583451249345160136517012994037751509,829421885018176231448334187833250445959690543246081858101511462615,29856945013237477975491969908252379,5516497791230301218431796682460,453163959293720417249621905030553108284139796053239778696684631810259289880682930509627751391786721591249350816800478,334954784226560478518836255961493714721132076131467389167678885068781844883346457909248660272799892313930301786136287,249134149354008804758083978471025973680371594725892475919542364761148300275908354515888546315369190437254093828427304690270707425,55317480812468739765096847688223212407230171120645160520115032129357145776743181277089427772410659546523605507812,233962301555048275485535035486210891493,49585502571511063009547314184133352452243135871438643351831009382149922618,8238815992434152771529924543057362562739952887668831747272663634440651283526598685849941778807451350886096727,6052917794373909058782631125992840875517960921806475018534058762477401,40891873363220617461566728757321567,67492380610020579504373141856725914113965694055783069673657660493337815314649896434710508856988627381194267402092,2743949592383983440026306608836556510995513967668980852061625426483460873284374183180602135291614265782454860727869087655,1588503935792325741066221675173262084448135316478038538744211818866538837356640128683785356850757261249751990007013407814570455202288333274324926,4529336991394108107160165049444378867807894413343138155486069503983421369422337079178008352328955301825561025649454456823,59955180184024960005773795963402528687150792212203306101518082481883342034193731085486974562462662988943941564151373383674698796960271366409100176030275322377248767]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5127497943761871241946308265185379659740141213938367358229502411681314458352814728416830505263023132078754916877466732106461187537845288927089611490319594665718680355696767215840860349340274557871370557648567751512180537299341916296772782857480599490357781391733358811022818896452031083366190889078208651086348073188514549067751285476410574602726079135063882647311131936083525152431036541257865419165629335737323358573452593463269442209421259695395379661209332857648421441963101713021085631947326791327987142574124843076182054122291541008624571215122252244790574288714951668732218534715391516103820193882023521615763340444007081155871587264920124166670612079778930441565202560770493464997258874433092416783075381381124603390900736752367435252633271620703232091545290657813263088860641485095069359132893293655546071453836823788007220127445923192400615718526928115071669828318590354184141086625240836385218429644457098488083127718103676865436829103885835376872384832368606785331854066671100721852566881354963452259886223605393002403632146430246354781476361104005696134304249405398972158685813838793845481638384353011966009132786778491616722477892249993582157632208618593819260760726938100204723524757377949518510065900712794474629958970225595061423602385207526239192045187149021267218496051899878788587495034867260909597177350813390266503369471709251513499260725034559332783711822743832706463142882978441987824551411985901717865010766814864169613827189830442621356146365040147470920984013377897629973908352625262154371641100306359803109547538384963189124291509136509450079703847350603162463331754148901541262889851675302900933699902897988764878713307992706809713788731068517964529159566420325565684900691872071599448028654431313134517538252659238681845820364119099330236044172583731444191451597132321448585818293348473486157553807338357970740104453484402485666400813853936217932636153799004295643695369289573760465421353434491238605983951015727887256814367941452932799876036584555839497875388736190696837487386812262121205950822392098694075344810324859701071953143685238938015494990476408530092912657332736178642513633772768624953339233860909315581877357569361796008801212172869120706718346800822297255855148027916952237668669581264824234962269061304588890622554623682886486976502778662131854723395455390800578042914313010984672963053429248382381993430089906057846479102122809588786877485279578248847411934404155094567314640696227624897551593857622116169671468659464702722925620802104064207331873179969126418587184402360871985235909334455844884311719351840014775790247853465504083028311341117846770374530578144415994996227128557637728022565901220613663707567737878242380173919248308293896503943649267206493603544409677767715361479754575848280138522098244931756182390635169103526935008874911392530448046472672237106233267684435144877705659442495155807969655357845820590065196253325662656416729842566898577791910600464068825829833914830725501332305268926248549602383223278808784934966685708194294858074378440023643671306967454781812235153200509807261592120043801850615600270990937747085034675806003090451342967706116321602)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1005714842826434664493398992072431953459466905233011687899495072563556064883618003643791721045831463313682,4605902979419581843800672640746738477985246890031021931604919775088208429317829722193055792355967990837125395,4605902979419581843800672640746738477985246890031021931604919775088208429317910871638511027603748175543902484,6770970158418733531699435357228726805266440448091414189039126438569514415639644291899300019200634362274095384,1005746011249395373807312854241237432177514459930705340880099126201428025043524465268632863489876578902431,360836164806680887602466093700188079480800042606585088854272756635469172734913615886607528090138713740088063090670648183411024383]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6703561067685645629961757237914113478990564433358481876992679439249280730713031742906178049867421514072224866298862160298657874448316079654740917442112234130804719848053016220323357797468318082241029402895140527582103131783950000859473860165680753603347712824723032588565513085522887727148427679057530595779671332657129158192226709261777990493440470461122251168343702200037594969964056543533412788229407899684260252813358705274455253792472803388182678738602514005374654364790674203082418005346146157330524633679863899378400872940988312814572614701083058503890547715648757853536079367565139544436144878259796146037254803790027399670481724017499158036216642441262741090901445464753754987815537269583586306101595545150491901392859778543407124767286871478930934875634317820485414458202946855413020187555823707542936953445860709101603610306041956443234082949685789979706332290225669540977141735343682727997202522824425206199873797914470975483140177377981700835608005995657728922937620515035292028778141443125139242887579851569967101499779678563000064903859401854699107576768534593616131282707774159038674575412368011661401143231047709683155974446785659928884113567370364951199440734156963501625114267972367621705475253426627640301861944752433141464660755219258943348210158003532261522999896805144846290285658188160939760213240870465550443839979115105001977577316864596440624089361789158161702541974927590508474053371737591447055594249283528947655328565245998374876745771017150472387492900787644740313892177384404364764474351101421797988719872907408206574923687552194522953916419947312655536494523209844367497630542402762477728721520374411907298867986559615516751743387030886616430367284789889179970227161695001504642091289031360342608649055490995569561111624923283667921618342784686191962040754194611851694572824562099420003659950816665993735174322598022994414941793548642093432236782427638304071181366760108856332347604477994656044114614844528214459973941325226729776034937208450944010406062735706941098785368990867135833357843424698414154314194878904676874208940592658008862146972446104565278545238464861318844202948066321410752944407253014787382963756690905488621828475871398037505567628072769038059897600415040808545064952455283408237000254461573828578362666130707688020500651454078981778696923549290979917100558765837336355051622150987019902362840142037532104175937189178556713213485209320816561567037400534772446596163209913700094279591384825811274309258705174294547265734438435616020834546486417878345899891180639939299651976303030556976791269665312352927021858410259474105443265257307292277313733775235710281892896381849389379834371416466343213215737161587527018979530509174043089696174596535568873076679337720114476291824514087666061370735622978173274657932781417399356)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1047161335086443202260275139115760702471063697188724770712165907439713761007545638944954753675,137805173750045562360393885040447770935086710488839557127216656838479418062497147876561947169808032416,29856964820279730287382827313308322,3046556999972293040376883477038995367900126720907784319677099481325681056218941533461485057414215189231336696107581416100,315254232085284384550766817493768823363178420810798195705495486350572075460041485312077863874473671274449604370866883,315254232085284384550766817493768762647364845045576492965202355075050216782218485914116828656810581557184251411145415,4605902979419581843800672640746738477985246890031021931604919775088208429318641038384242487739010276590199497,180782877794034987967816578432097329866,4660951431707867741027427387525295298080519079799360863842305563666772925287819019531358530909034983572218575,37731557207405214464415110272997281611655142523134131663707502797522603452972325211425575021276451489943635731229,233962301564954213651421275944488280862,289791906777763158809924283651164087084,312791155741088583961929295905162931859432085601842617057498901030593659893256816200432942774441512556665314077680430,1022715907205861082628531876975243211846905040024621871032760614730778657138012138033675084597,334985658634514376574805911455626175362,1014552345612439061186641363230018970456059060686391688169050337620007262934351994528908747651,2562385147830997679816124792055094737792475059562840074045165960815151959180257975222511298168539716206510624981219648388,38182514128550852534415197254048209455497080761943678840149326953003034954395635962073938888755931206071611401093,38182514128550852534415197254048209455497080761943678840149326953003034954395635962054131848127365121673225413510,1022715907206098259203066392871716201596839007314128011900882544217973915484030596472388035463,1022715907206098217588848719531156033257270148597034875308425963881468139589628816934641443720,124843250391367602075369420055598725677888498817779623514723536302310286478087172533625737,38182514128550852534415197254048209455497080761943678840149326953002678120692393903761212997349627074298528244618,2562385147830997679816124792055094737792475059562840074045165960815151959180257975221181664524562727300198338975913583499,656327848222824095232057176865271115650314904304452039741853788735785014396624089528743575338012049350286517620286348,79967838809715181610922052839616897914905537408721923160825253678671228794328347507948071161019805171047169368974,2562385147830997679816124792055094737792467645250294718939968113982294980337145167005915725117653159665675765887619146639,1137860329427606313145178507535575367962783513629838380241986848733224660691044843133690745452869852439440,4660951431707867741017480133550806818297983491448202983401699379542375503379953099436617761093837840476906385,3712417660000605565452571413610628403149017409821064681551099096403954612591596836521285530554573939636129879311769510802,38182514128550852534415197254048209455497080761943678840149326953002990352907232986239958995891635833903614370707,38182514128550852534496690630134287434461826390785164605757043621272802688207392199623505013735772870724661912468,38182514128550852534415197254048209455497080761943678840149326953002901149924444778335089674446295315902575518613,80118145535012706937506979597811415484657581091852055632550511320286256640212901553801705973878423992955702453142,312791155741088583961929295905162931859432085601842617058503286399000862569438281852184261446325056542315637930828695,312791155741088583961929295905162931859432990669292001226216547951068354392121334865866823175993653866255068659032984,37731557207405215999851373656902190299355694455185755405681134478779595361093688314227718052649607203504447923097,453161253772665061793743376348905606967872498691114580360245523475778803050338614424761966978174246234077178779247514,37731557207405215799598509496808600594996808968608562958202840952705945252781450138985025229711993030331280237467,651402597448274785330522296852753163924679936895643858908360252060254299175186938202316792056151435021295276123071388,3268472793109484772367234631362217066380393326135087851043361751432682065730350459109564290638321757944290221549282239389,1128901350458895094313655740902012921002611987624055082769520693715336508503096552822206399009753307128734,43053832352612771004423300560426269063562647445694064700631687823243042389143609123828989067501909003614820953763726487561119,4660951431707867741017480133550806818297983491448202983401699379542375503379953079629577132527753442090918816,38182514128550852534415197254048209455497191243810058743434637201058148729506998884943988668462275434273451385761,4660951431707867741017480133550806818297983491448202983401699379542375503379953148966309181163135073479926690,20991059131031532993053694296515336091995894949890414337556217143836251795890269575822689818954439059545214116432126371013539,20991059131031532993053694296515336091995894949890414337515773929411618809878522342466287991528440586782387436225263434834852,38182514128550852534415197254048209455497080761943678840149326953003034954397630047486242067328181130626357896101,38182514128550852534415197254048209455497080761943678840149326953002990352905238900807848776690819824950213452710,334955235183481624156906256048474765552645041455547096308348696813289427736728594796256935087111719233405379667927975,3712296990905672186214345739050234732280811509277610642312778640798806587786126880261379624135683736817708309318274753450,11539956796951374457588558358465932199083480413791873349963684184062264206876583822746810806675561208181790419906764733846085152142369707,1128899983360340649804694884096108761415516210929741358995603914363811231792119762604796210225516497707948,826535263452210327648803461401321501215136305369590673887830753372374038586169054079155814990741411832750,44217831929270890320183774146864048,4605902979419581843800672640746738477985246890031021931604919775088208429317910802313868827622452780656075698,285799435537612702230394084892914164659,30493768945598047624336909707803619306823747708256581915578241401722443817365145322920509099852931116230831012154650117907381,7358112523893965311071368104996959994798317250814967709002207812674450349490955334697947461672060279144424422,38182514128550852534415197254048209467257656590799630788202862234284626697308500635901806179261490318010036102126,60277657795739363828296647516135096277387814918676215472146086401429097263029906101924818606301131967915123385343]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 13947061373436999006794869333594564321203403512380108109297524297458201259324928098031439802299307696423014500921691905098178722530125896792239004842992162486704252700312184209399343728673416439512357722200551117153475056621450720186689320659202087341762337568458596417129374863815287988149714294491984704388186483992958904295579959212909180697158738113726117366569971273583564856528451500368446725105673784360919466408606157256509175314037935918455683387465166078055378826184924190248524292374078065721819763231971592581553574337314450393122900938723789729629562396781043573008010749891437912141704297489406176998374079283398036604582927953009068203549036031129336314766137102408531325288323822794558854652126932268246610793153856651744589620139357724755639879868586009652350667986477684717144186986650843699107917141639740257821487412320124598154530194122263968722983545528729175496421211421994696783261049938744033053211538598168714142233276118074539314055404741880926427442147326362641031906832334452452861041017139416769022776773192609018880300601937643951089353218171200784412513224202867203967763040442317004469966604350440599882226608537345930742961174483819560313104828789215732611746760199839641794124824953148570511926012530741005259118184157753562871902442312727283031661420614052355902956005152699092120976229341064945890979730729914291243880019024502406280285056972866732958199575384184893707382447854731196055439043497706061714375424578614578729489752901355817916154274279818675390078394090257441185453536071484243079294792799848339755263560143425796868793496519622795950208208221193229090387474413621920196804966819554992216907180995460405358332478550993906345553738598016879805155113319473191603017244135508874197677586386973970518633427760887823093176039538940092606494635130078279465479986773747892701912207804393612057230632909666049976769963363385672642855024066827433274253208709892538640261176360107944895185248991279349757481290285078272069284118646637989129839554554115003066974260050196461248977216321641740518567110026717998766406048602998706748865062603031177732681994585790800491685553853924802595801232207463689936493849247199799110883778865229666671405166162123924510915449140993891423959281883127907976042047965244022562122641241820344919757096480374552542224736309972035403300015543680002891448092157778952205934398469818626205063577286827417330600288376570178549531151512815697642900581579867975823155345106306819207735093011477230575938711331004286118194333807156481692301031608597707288830733618290557473795722788808672165108595948581050296947439976921138702883578874607632559867026998062501035480976453146028003362443162291488129243431489944131019237149567283744412105783418182179774347025327972314598417683070494888542616080439477122477622932658204958764149049218748207759845649424616904229038300465481267885632716345660413007229231691488376196899857086455778290625454524307725756720709925116983069284199168389781442969567821926745054082705372421690357696560103536974722378218439353924087506693945963585468793420698182466550205469471945225308488328053077172175843623961)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6770970158418733531699435357228726805266440448091414189039128265535856619524916672334328669600255014546285614,149014833714554517276139086788937016125201412165335987396504653790053164679285981019411892805468005518,312791155741088583961929295905162931955774722791830575416957847423257834848882261823290405216652073663648886459311369,38182514128550852534415197254048209467257656590799630788202877200792679002304599235671920589936286549044166239518,4660951431707867741017480133550806818297983491448202983401699379765404735431233450251131976760015195033675045,4660951431707867741018475569269919138521533473123226237825327177542416698923746420288123797331795297385424169,4660951431707867741035384559307851884355005195769709972755002183913250592530564571253590975926015586073683242,312791155741088583963464732151637057483894294375036529137697194667449783229127668457049440050314013128353852598363435,38182514128550852534423351863459177582769948418699889206533204504678293826018710585891926023617136098148863812908,5376637732641374988141012392880300979407379696062071109565267241708919242216416105587807114110510140684312988280051311920,312791155741108742486530277070645522915678765771167588853573056217482825373264261211822882031821012073056693645321531,38182514128550852534496690132750342621793130201936683274347968554984076677139295399120408982771935099278623614301,568963797815901823855097923028804696256385544966303752688699885045947685080746722106750891348153973450081,562244016042429424292074296966154599363433458255739972905900123721379788588522014129054528188015865603427,27098557094836157474877052851299687,3046556999972293040376883477038995367900126720907784319677100686553734179115502411666787865720572027821481859156877092211,312791155741088583961929295905162931859432085601842617057498901030593659893256806230005821804782226380040042690225524,285799435537611493009426565084386633078,3722383904491949172892689173315871497415008265168039784616484546108696755049456216176819958478141005399271363788408989047,453161253772665061793743376348905606967872498691114580360446611410669061522776963288276502136134597754430793598477688,38182514128550852534415197254048209467257656590799630788202877200792679002304599235691732467596296665263654413689,312791155741088583963264434478156040136003691199526319545122428878017868031637154235034040219501808169710189405119866,2562385147830997679825694548046116173057008675971281877700505238361051979155246114639037025081253471518901787620223853947,312791155741088583962029473262893846978088839549787856532551306448713807601675775281342145215159039661658404642989436,1353055303008051119527580991129434665221248265646515581,38182514128550852534423351863459177582768402211825469340265080238427477597583330675198385391797311955108270024062,123846721876518440086259932034914425101505510773906089300735788743746041011829250932909439,20743142938124297482777849731129234594265164248527083911512196451902989589981967030676994977044491930036035383628390488712580,3268310416200407090720854353289,15578148459308954308956952320288157,29089025011918769516702723207902926325526573540743872964473024666766415771492622938281382487597935585706199743588185820734936,568963797815901823855219339834568804323341049202849830331090071758022729999940155622098998998647175226844,68633302739554373082528600703876469113842781573280244844260827553477224906874837002789585867602240991,7185194410954048993993872903572802449960295527462067431608255867102694,16855295421220637009616383085639068434225599579846099845697955977086232355848904421740107010254313,244591987909753947908883960213991237098,11539956796951374457588558358465932199083480413791873349963695040343881946870180423923422321530214283115540888924132599385890485769971185,6752628889272586432006111935109178522509410646122755108506081908190574335648300099922143757387919888039912951,38182514128550852534451870367127860387976160451463200634519800795938800694201206408889496005360263426098912667130,1125047555835537428848854260768638562526385773012114432118305782458763171983917087702937965496342399064316565143376852106717498842985976758904319]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 130047191273388410234893859261689926528763344672032603137309269896894237651494087652831401491376314328198531446013686089488607388321403945879084565427891174122405330695175336615965599931195019963849314741635055318438807320165728439725827509030001518781677620718477217121070169931093027975491767176009878164839825565384758986524256074726490140985425843536075727164124909019123362777971289448946760728385169809652766288162450395260499551222739160164154895518438186969816754240389136361797224269415571210577085843361671447975352713383089709272610827170229675846824128311017387751414470942853912900135945407888398492482473302458274752690022133333675567822420269357672331655511539104139427282766800938684116434503011764623592958869875879744528990449748865726923542322449988975003741510013354158505384550246696063614188551071312256992046937060181811293473177630834852944026105150825445302896073332774605819498652548055863644976239297259097013366132318203168664038179046938430787957954376784302584802456923653052358008586986163670644210892216727576340527682738757680523232489073723971469686169331497418189027396038753194496654789224293368797132601001656169635889696725662536505765722424412208076160290052688352987787931154218151524504064078197951454168440751131266428696361212251766815793593339328609789564684473361390038426477676270535467677962997942757279669769235345058489357207335543956928361582095390835769599957507334400344378434186752717369576489079147469931054736445434385305027483304349169864917635083317588725473435780485933961505179194858884038331363216341755959276308831371458640675373630992036275998842078718008203384490082145608184110238257328233905538519060479817493818194863123864019721255415069586964231560646068807638504425531544208433984228761161755220575128827207361814067651431599347174802971723577801145497613357434220774138495896435847827269832065679837750290971504972363714972424231347133295845695670789430543262830767817586669705013062409936471114383535222686066199482703671161126789496562999695711614141583223223902640155135067658370702592084345005852395030121908361250741557095650517128086641009902981292851303296276713678579624147886669765752693541582204321502208267444022865933363316325857460381653078404529842108815151550414385747917596918321440297840597662992481266413567767839765911957968729657651413095253051557322186932211512143061482329559461100636945969017535724602018576787155607917308426731312483564656572675073009108108601598780412339232696424078511994953283496729485285323839155912464161849881766968595577377069339877108169536308783240355391952639492329307229807445370652868075324529696142225174638847161449476354236078417092840016546359944263452909831160834781043351518114109174967937880382865200725014963608221282194791197463033971661487595200086049151409023639549395256976595808479769053091626554639750454166033990797584996004081714154024339160493698169212936727355339705180565237479330713384666607820302144479078954871563763709271949818339277125722166591769672117257469225996136821947562572223468887571029306343311682)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8478221264718500135163558540718089385878526611937928434420790617045669029500150587404781923444579]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 356 s11 9728 (Replay.Compact.unpack 356 9728 377876752963683340611721824189557613812391204926325267418422208130951855772895069101363015749224247611897579875420641432661323795739275744362377640107407438353890734694404894123925962146907163162394203954761639735709271922713863744228035771015554614467324008039734677184787354960646063793513733550626855690045860328236854803826110481404721530778256777197434846329763368236602299960848515376861729490758547216219672727977678560460104568688583695972801506889381558999889391418568630089792566884160362151054787071729931758372317089661538683302114545465650967278797595962861822696290335646771266302857856342295706074233650789668621898463987363885493266278257099879490503255712604279716755043469533669155731229195770326127600520957753872178410118221563371904966040037792934254820141765861993384795704034112149714456359835165151731243778677023073748369219582584802322847521387841298791137221719028199973937276811648359768842634303962845147033412000384479807034310420904326057316594526492377354754301442629063877476005831588752136451724526613309836421593703856578777797087114564513745724473983785559220777065454065662715118675471913374372636980429790854565773846541068449887734757282565384774013754712151181698989582452988970822542559383145578340223281319931853221675005788791802098212567343271474348656124887340625325164683437698231367618909968829210372938678192036288171307066307032377409575941583525703992377061917109743902818058613187090722720132964494286587151063858932265590448960397477762387526197781645001112563703183519637174812428629610706010383051124898653764521539219336646955818157528281450211779181259197988110658912197809772849668839223669459219298738715583387373128170692673382792423144284884080084073246255517230550743809218914116136007832006847683191440706226574764797982629344064863493755185994622309747976451052322953366163313449587134191049714449944749695727411192256663446764318858987669257052089224906383269184585340697155482249571782492360289090759093916071930429078393878417)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151037801232743981757980216988709712751799354232399826755261037484965896 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))) 10083
  rw [show get s12 10083 = 33471151037801232743981757980216988709712751799354232399826755261037484965896 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151037801232743981757980216988709712751799354232399826755261037484965896)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b40 : f 40 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151037801232743981757980216988709712751799354232399826755261037484965896 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151037801232743981757980216988709712751799354232399826755261037484965896 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=80 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b40,b48,b49,b56,b60,b61,b63,b65,b76,b77,b80,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b40 : total t p u 40 = false := by
    have eq : total t p u 40 = true ↔ (∃ i, q i = (fun h : Fin 6 => (39 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 39 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 39 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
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
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b40 b48 b49 b56 b60 b61 b63 b65 b76 b77 b80 b86 b112 b113 b124 b125 b127
