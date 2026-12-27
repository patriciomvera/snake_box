import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72020360470531) (leaf 72022507954179)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37935634227203) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4342021)) (.fork (leaf 8246941245443) (leaf 39033266823171))) (.fork (.fork (leaf 21441483431939) (leaf 39035280089091)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 653673446877058986332691415044) (leaf 4227337)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463))) (.fork (.fork (leaf 4210959) (leaf 4342031)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831885) (leaf 18143082815497)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 53331750035473) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 683387635040142859982382211090) (.fork (leaf 683387635040034771392100712452) (leaf 4227349)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4325653)) (.fork (leaf 4342037) (leaf 30238650343447))) (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 65426780774423) (leaf 84114854322197))))) (.fork (.fork (.fork (leaf 48929945329673) (leaf 48932092846089)) (.fork (leaf 53332286906393) (leaf 85216110829595))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 34636831121435)) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 53328528793625))))) (.fork (.fork (.fork (leaf 53328528793617) (leaf 18143888220177)) (.fork (leaf 53328528777241) (leaf 53328528777233))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 70925010083873)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4358437)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 30239724199943) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638307647527) (leaf 4260135)) (.fork (leaf 57727112241161) (leaf 57728185999397))) (.fork (.fork (leaf 57727112224777) (leaf 57728185999369)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4374827) (leaf 95110776053773))) (.fork (.fork (leaf 95115071037483) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95111849811981) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (leaf 4309293))) (.fork (.fork (leaf 4358445) (leaf 4374829)) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61026049777679)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61027123585039) (leaf 96214716899343)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 32439284441139))))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (leaf 4210995))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762606125262424593148619816980) (leaf 4227381)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4358453) (leaf 767577834835439090877182820374))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 35737953558569))) (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 31339638497305)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 772530199529254877038446444568)) (.fork (leaf 4358457) (leaf 4374841))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 32439015923739) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 33538661785629)))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 34638576148527) (leaf 34638307647519))) (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4211007)) (.fork (leaf 4358463) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 802244386511814691661852196868) (leaf 802244386511814693861076803650))))) (.fork (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4309317) (.fork (leaf 4342085) (leaf 4391237)))) (.fork (.fork (leaf 47834057990151) (leaf 807196751205625974773244248070)) (.fork (leaf 4211015) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 4292939) (leaf 4309323))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132458688581) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188))))) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 61029271330891) (leaf 52232104534031)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61028197556239) (leaf 61029271330831)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 53332689952847)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 53331750412365))))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62128917192781)))) (.fork (.fork (leaf 53331750395921) (leaf 62127843418129)) (.fork (leaf 62128917192721) (.fork (leaf 63227757764691) (leaf 836910939368709852820780105746)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 64327403610181)) (.fork (leaf 841863304062557166928214392852) (leaf 53332555800661))) (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 53332690018391) (leaf 4211031))))) (.fork (.fork (.fork (leaf 53332287348821) (leaf 53332287348761)) (.fork (leaf 53332287332377) (leaf 851768033450220264447797690392))) (.fork (.fork (leaf 4276569) (leaf 52233044189211)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 53332555817037))) (.fork (.fork (leaf 68725987057755) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718556701) (leaf 70926889394269))) (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150)) (.fork (leaf 70927023611999) (leaf 4325727))) (.fork (.fork (leaf 53332690051161) (leaf 70925010329633)) (.fork (leaf 70925010280481) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801751228515) (leaf 124802288099427))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328209031237) (.fork (leaf 61029942616163) (leaf 57731273482279)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 62129454243881)) (.fork (leaf 62129454227497) (leaf 891386950410702958152473182248))) (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 4358505) (leaf 4391273))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 62129722466349)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 62129856929871))) (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)) (.fork (leaf 4211055) (leaf 4260207))) (.fork (.fork (leaf 4358511) (leaf 62129856946281)) (.fork (leaf 70926084202601) (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (leaf 65428660183091))) (.fork (.fork (leaf 67627683438675) (leaf 68727329415221)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 4325749)) (.fork (leaf 4391285) (leaf 69826975031351))) (.fork (.fork (leaf 926053502972490749277473914966) (leaf 4260215)) (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023841403) (leaf 68727732084845)) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))))) (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4391293) (leaf 70927023824959))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 4235779) (.fork (leaf 70927023841393) (leaf 70927023841377)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 30] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926084087873) (leaf 74225961426947))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 110512261243017))) (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 113811198697607)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 134704470073493))))) (.fork (.fork (.fork (leaf 4522389) (leaf 87421443301511)) (.fork (leaf 118208171548823) (leaf 118207768879239))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 119311441272983)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 88520954912905)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101715094446217) (leaf 119307817394313)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 103914654638235)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)) (.fork (leaf 105014032031895) (leaf 106113677910169))) (.fork (.fork (leaf 106113677893785) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 96218610196615) (leaf 127004935774343)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 4456871)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506023) (leaf 4555175)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 130303739125805) (leaf 97318390243373)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) (.fork (.fork (.fork (leaf 105015105904807) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526761)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751766697)) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4571573) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136902151184553)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 140200686117051) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 106115557171361)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 117111478853765)))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 114912724066501) (leaf 119311307448517)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510330736837) (leaf 4473285)) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))))) (.fork (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 4587975) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 129207314784459))))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4489677)) (.fork (leaf 4587981) (leaf 113813078204559))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535577249675705230868558) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4489679) (leaf 114912858317001)) (.fork (leaf 1148880900271092483464258256976) (leaf 4506065))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (.fork (leaf 4587987) (leaf 134704470204565)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134704470204501) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669)) (.fork (leaf 4440533) (.fork (leaf 4587989) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 135804116066391) (leaf 118210855886935)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737994057491022557568614486) (leaf 4407767)))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (leaf 138003407790235))) (.fork (.fork (leaf 121510733455565) (leaf 121510330736797)) (.fork (leaf 122610245099727) (.fork (leaf 140202699612367) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 4563499)) (.fork (leaf 127008828317795) (leaf 127008828055651))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 4588005) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 136904835915977) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136904835670185) (leaf 138004481728715))) (.fork (.fork (leaf 130307900154029) (leaf 130307497500845)) (.fork (leaf 140203773485263) (.fork (leaf 140203773452495) (leaf 140203773255855)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 134706483716307)) (.fork (leaf 135805995344083) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 140204444672243)) (.fork (leaf 136905775538391) (leaf 140204444672231))) (.fork (.fork (leaf 140204444672215) (leaf 141304358969591)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4588025) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643)))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 1262776220732490710621275799678)) (.fork (leaf 4432411) (leaf 141304358969537))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559))) (.fork (.fork (leaf 1318945) (leaf 1335331)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 16 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1679437))))) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 118207768354841) (.fork (leaf 99517546799151) (leaf 138000722780211))))) (.fork (.fork (.fork (leaf 138003004481621) (leaf 1335307)) (.fork (leaf 11275427880) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 42 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(jointC h 4 0 16 1 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 14228217940) (leaf 14362435670)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 14228283476)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩,⟨(jointC h 8 1 19 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 11274616867)) (.fork (leaf 11275624488) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (.fork (leaf 13423108168) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩,⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (.fork (leaf 105564391079976) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 117659019165736) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 105564793733166))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 116559910174766)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 41 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩,⟨(jointC h 19 0 35 0 (by decide)),⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 42 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 105565330604086))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 12885450816) (leaf 13087801408)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109964048269376) (leaf 112163071557696)) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13691805772) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 116562057658446)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 35 0 37 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),⟨(jointC h 37 0 42 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 117661971955796)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (.fork (leaf 2531339) (leaf 2629643))))) (.fork (.fork (.fork (leaf 2629771) (leaf 2727947)) (.fork (leaf 2891787) (leaf 2891915))) (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3121163) (.fork (leaf 3350667) (leaf 3481739)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 21 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩,⟨(endpointC h 4 0 61 0 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530891) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3743883))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3793035) (.fork (leaf 4137099) (leaf 2236563))))) (.fork (.fork (.fork (leaf 2433171) (leaf 2547859)) (.fork (leaf 2629779) (.fork (leaf 2891923) (leaf 3022995)))) (.fork (.fork (leaf 3121299) (leaf 3350675)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3678355)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 1 38 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 26 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3842195) (leaf 4137107)) (.fork (leaf 2236451) (leaf 2236579))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2465827) (.fork (leaf 2482339) (leaf 2531363))))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2727971) (leaf 2891811))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3121187) (.fork (leaf 3121315) (leaf 3350691)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 21 0 (by decide)),⟨(endpointC h 16 1 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩,⟨(endpointC h 16 0 61 0 (by decide)),⟨(endpointC h 16 1 61 0 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3530787) (leaf 3530915))) (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3743779) (leaf 3743907))))) (.fork (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4136995) (.fork (leaf 4137123) (leaf 18322096168)))) (.fork (.fork (leaf 19932708904) (leaf 20738015272)) (.fork (leaf 21543321640) (.fork (leaf 22348628008) (leaf 23690805288)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 0 22 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 35 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 0 59 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 25 0 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764547112) (leaf 25569853480)) (.fork (leaf 28925296680) (leaf 30133256232))) (.fork (.fork (leaf 30670127144) (leaf 30938562600)) (.fork (leaf 31072780328) (.fork (leaf 31475433512) (leaf 33891352616))))) (.fork (.fork (.fork (leaf 34294005800) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 20738064430))) (.fork (.fork (leaf 21543370798) (leaf 22482894894)) (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 25569902638)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩,⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 35 1 (by decide)),(endpointC h 19 0 37 1 (by decide))⟩,⟨(endpointC h 19 0 38 1 (by decide)),⟨(endpointC h 19 0 41 1 (by decide)),(endpointC h 19 0 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 62 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 38 0 (by decide))⟩,⟨(endpointC h 22 0 47 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27448950830) (leaf 28522692654)) (.fork (leaf 30133305390) (leaf 30670176302))) (.fork (.fork (leaf 30938611758) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 20335460404))))) (.fork (.fork (.fork (leaf 20872331316) (leaf 21543419956)) (.fork (leaf 22885597236) (leaf 23690903604))) (.fork (.fork (leaf 24764645428) (leaf 25569951796)) (.fork (leaf 27448999988) (.fork (leaf 28522741812) (leaf 30133354548)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 26 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 41 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩,⟨(endpointC h 25 0 11 1 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 33891450932) (leaf 18322210870))) (.fork (.fork (leaf 19932823606) (leaf 21543436342)) (.fork (leaf 22348742710) (.fork (leaf 23690919990) (leaf 24764661814))))) (.fork (.fork (.fork (leaf 25569968182) (leaf 28522758198)) (.fork (leaf 28925411382) (leaf 30133370934))) (.fork (.fork (leaf 30670241846) (leaf 30938677302)) (.fork (leaf 33891467318) (.fork (leaf 17516986432) (leaf 18322292800)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 37 0 (by decide)),⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩,⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩,⟨(endpointC h 26 0 59 1 (by decide)),⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932905536) (leaf 20201340992)) (.fork (leaf 20738211904) (leaf 21543518272))) (.fork (.fork (leaf 22348824640) (leaf 22885695552)) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25570050112))))) (.fork (.fork (.fork (leaf 27449098304) (leaf 28522840128)) (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 30938759232)))) (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 33891549248) (.fork (leaf 2236483) (leaf 2236611)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 21 0 (by decide))⟩,⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩,⟨(endpointC h 31 0 59 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2531395) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2728003)) (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 3022915))))) (.fork (.fork (.fork (leaf 3023043) (leaf 3350723)) (.fork (leaf 3481795) (leaf 3530819))) (.fork (.fork (leaf 3530947) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743811) (leaf 3743939)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 0 35 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 4137027) (leaf 4137155))) (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 20872495176))))) (.fork (.fork (.fork (leaf 21543583816) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 25570115656) (leaf 27449163848)))) (.fork (.fork (leaf 28522905672) (leaf 28925558856)) (.fork (leaf 30133518408) (.fork (leaf 30938824776) (leaf 33891614792)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 22 0 (by decide)),⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 23691100236)) (.fork (leaf 24764842060) (leaf 30133551180))) (.fork (.fork (leaf 33891647564) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20738326606) (leaf 21543632974))))) (.fork (.fork (.fork (leaf 22348939342) (leaf 23691116622)) (.fork (leaf 24764858446) (leaf 25570164814))) (.fork (.fork (leaf 28522954830) (leaf 30133567566)) (.fork (leaf 30670438478) (.fork (leaf 30938873934) (leaf 33891663950)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩,⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩,⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 35 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 22348988500))) (.fork (.fork (leaf 24764907604) (leaf 28523003988)) (.fork (leaf 28925657172) (.fork (leaf 30133616724) (leaf 30670487636))))) (.fork (.fork (.fork (leaf 30938923092) (leaf 31073140820)) (.fork (leaf 33891713108) (.fork (leaf 18322473046) (leaf 21543698518)))) (.fork (.fork (leaf 24764923990) (leaf 25570230358)) (.fork (leaf 28523020374) (.fork (leaf 30133633110) (leaf 30938939478)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 22 1 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 38 1 (by decide))⟩,⟨(endpointC h 41 0 59 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 61 0 (by decide))⟩,⟨(endpointC h 42 0 19 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72020360470531) (leaf 72022507954179)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37935634227203) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4342021)) (.fork (leaf 8246941245443) (leaf 39033266823171))) (.fork (.fork (leaf 21441483431939) (leaf 39035280089091)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 653673446877058986332691415044) (leaf 4227337)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463))) (.fork (.fork (leaf 4210959) (leaf 4342031)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831885) (leaf 18143082815497)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 53331750035473) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 683387635040142859982382211090) (.fork (leaf 683387635040034771392100712452) (leaf 4227349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4325653)) (.fork (leaf 4342037) (leaf 30238650343447))) (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 65426780774423) (leaf 84114854322197))))) (.fork (.fork (.fork (leaf 48929945329673) (leaf 48932092846089)) (.fork (leaf 53332286906393) (leaf 85216110829595))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 34636831121435)) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 53328528793625))))) (.fork (.fork (.fork (leaf 53328528793617) (leaf 18143888220177)) (.fork (leaf 53328528777241) (leaf 53328528777233))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 70925010083873))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4358437)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 30239724199943) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)))))) (.fork (.fork (.fork (.fork (leaf 34638307647527) (leaf 4260135)) (.fork (leaf 57727112241161) (leaf 57728185999397))) (.fork (.fork (leaf 57727112224777) (leaf 57728185999369)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4374827) (leaf 95110776053773))) (.fork (.fork (leaf 95115071037483) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95111849811981) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (leaf 4309293))) (.fork (.fork (leaf 4358445) (leaf 4374829)) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61026049777679)))))) (.fork (.fork (.fork (.fork (leaf 61027123585039) (leaf 96214716899343)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 32439284441139))))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (leaf 4210995))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762606125262424593148619816980) (leaf 4227381))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4358453) (leaf 767577834835439090877182820374))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 35737953558569))) (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 31339638497305)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 772530199529254877038446444568)) (.fork (leaf 4358457) (leaf 4374841))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 32439015923739) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 33538661785629)))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 34638576148527) (leaf 34638307647519))) (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4211007)) (.fork (leaf 4358463) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 802244386511814691661852196868) (leaf 802244386511814693861076803650))))) (.fork (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4309317) (.fork (leaf 4342085) (leaf 4391237)))) (.fork (.fork (leaf 47834057990151) (leaf 807196751205625974773244248070)) (.fork (leaf 4211015) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))))))) (.fork (.fork (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4211019)) (.fork (leaf 4292939) (leaf 4309323))) (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132458688581) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203943693542834188))))) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 61029271330891) (leaf 52232104534031)))))) (.fork (.fork (.fork (.fork (leaf 61028197556239) (leaf 61029271330831)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 53332689952847)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 53331750412365))))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62128917192781)))) (.fork (.fork (leaf 53331750395921) (leaf 62127843418129)) (.fork (leaf 62128917192721) (.fork (leaf 63227757764691) (leaf 836910939368709852820780105746)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 64327403610181)) (.fork (leaf 841863304062557166928214392852) (leaf 53332555800661))) (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 53332690018391) (leaf 4211031))))) (.fork (.fork (.fork (leaf 53332287348821) (leaf 53332287348761)) (.fork (leaf 53332287332377) (leaf 851768033450220264447797690392))) (.fork (.fork (leaf 4276569) (leaf 52233044189211)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411)))))) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 53332555817037))) (.fork (.fork (leaf 68725987057755) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718556701) (leaf 70926889394269))) (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150)) (.fork (leaf 70927023611999) (leaf 4325727))) (.fork (.fork (leaf 53332690051161) (leaf 70925010329633)) (.fork (leaf 70925010280481) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801751228515) (leaf 124802288099427))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328209031237) (.fork (leaf 61029942616163) (leaf 57731273482279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 62129454243881)) (.fork (leaf 62129454227497) (leaf 891386950410702958152473182248))) (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 4358505) (leaf 4391273))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 62129722466349)))))) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 62129856929871))) (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 906244044492244896076461097006)) (.fork (leaf 4211055) (leaf 4260207))) (.fork (.fork (leaf 4358511) (leaf 62129856946281)) (.fork (leaf 70926084202601) (.fork (leaf 70926084186193) (leaf 911196409186092209084383756336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (leaf 65428660183091))) (.fork (.fork (leaf 67627683438675) (leaf 68727329415221)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 4325749)) (.fork (leaf 4391285) (leaf 69826975031351))) (.fork (.fork (leaf 926053502972490749277473914966) (leaf 4260215)) (.fork (leaf 4301323) (.fork (leaf 69827377979507) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023841403) (leaf 68727732084845)) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))))) (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4391293) (leaf 70927023824959))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 4235779) (.fork (leaf 70927023841393) (leaf 70927023841377)))))) (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926084087873) (leaf 74225961426947))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 110512261243017))) (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 113811198697607)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 134704470073493))))) (.fork (.fork (.fork (leaf 4522389) (leaf 87421443301511)) (.fork (leaf 118208171548823) (leaf 118207768879239))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 119311441272983)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 88520954912905)))))) (.fork (.fork (.fork (.fork (leaf 101715094446217) (leaf 119307817394313)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 103914654638235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)) (.fork (leaf 105014032031895) (leaf 106113677910169))) (.fork (.fork (leaf 106113677893785) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 96218610196615) (leaf 127004935774343)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 4456871)))))) (.fork (.fork (.fork (.fork (leaf 4506023) (leaf 4555175)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 130303739125805) (leaf 97318390243373))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) (.fork (.fork (.fork (leaf 105015105904807) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526761)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751766697)) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4571573) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 106115288604825) (leaf 136902151184553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 140200686117051) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 106115557171361)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))))) (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 117111478853765)))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 114912724066501) (leaf 119311307448517)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330736837) (leaf 4473285)) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))))) (.fork (.fork (.fork (leaf 119311441666247) (leaf 4407751)) (.fork (leaf 4587975) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))))) (.fork (.fork (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 129207314784459))))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4489677)) (.fork (leaf 4587981) (leaf 113813078204559))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535577249675705230868558) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4489679) (leaf 114912858317001)) (.fork (leaf 1148880900271092483464258256976) (leaf 4506065))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (.fork (leaf 4587987) (leaf 134704470204565)))))) (.fork (.fork (.fork (.fork (leaf 134704470204501) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 136905641107669)) (.fork (leaf 4440533) (.fork (leaf 4587989) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 135804116066391) (leaf 118210855886935)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737994057491022557568614486) (leaf 4407767)))) (.fork (.fork (leaf 119311441764553) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (leaf 138003407790235))) (.fork (.fork (leaf 121510733455565) (leaf 121510330736797)) (.fork (leaf 122610245099727) (.fork (leaf 140202699612367) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 140202699514015) (leaf 4563499)) (.fork (leaf 127008828317795) (leaf 127008828055651))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 4588005) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 136904835915977) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136904835670185) (leaf 138004481728715))) (.fork (.fork (leaf 130307900154029) (leaf 130307497500845)) (.fork (leaf 140203773485263) (.fork (leaf 140203773452495) (leaf 140203773255855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 134706483716307)) (.fork (leaf 135805995344083) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 140204444672243)) (.fork (leaf 136905775538391) (leaf 140204444672231))) (.fork (.fork (leaf 140204444672215) (leaf 141304358969591)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4588025) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791643)))) (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 1262776220732490710621275799678)) (.fork (leaf 4432411) (leaf 141304358969537))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559))) (.fork (.fork (leaf 1318945) (leaf 1335331)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1679437))))) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 118207768354841) (.fork (leaf 99517546799151) (leaf 138000722780211))))) (.fork (.fork (.fork (leaf 138003004481621) (leaf 1335307)) (.fork (leaf 11275427880) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))) (.fork (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 14228217940) (leaf 14362435670)) (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 14228283476)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 11274616867)) (.fork (leaf 11275624488) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (.fork (leaf 13423108168) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))))) (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (.fork (leaf 105564391079976) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 117659019165736) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 105564793733166))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 116559910174766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 105565330604086))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 12885450816) (leaf 13087801408)))))) (.fork (.fork (.fork (.fork (leaf 109964048269376) (leaf 112163071557696)) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13691805772) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 116562057658446)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 117661971955796)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (.fork (leaf 2531339) (leaf 2629643))))) (.fork (.fork (.fork (leaf 2629771) (leaf 2727947)) (.fork (leaf 2891787) (leaf 2891915))) (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3121163) (.fork (leaf 3350667) (leaf 3481739)))))) (.fork (.fork (.fork (.fork (leaf 3530891) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3743883))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3793035) (.fork (leaf 4137099) (leaf 2236563))))) (.fork (.fork (.fork (leaf 2433171) (leaf 2547859)) (.fork (leaf 2629779) (.fork (leaf 2891923) (leaf 3022995)))) (.fork (.fork (leaf 3121299) (leaf 3350675)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3678355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3842195) (leaf 4137107)) (.fork (leaf 2236451) (leaf 2236579))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2465827) (.fork (leaf 2482339) (leaf 2531363))))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2727971) (leaf 2891811))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3121187) (.fork (leaf 3121315) (leaf 3350691)))))) (.fork (.fork (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3530787) (leaf 3530915))) (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3743779) (leaf 3743907))))) (.fork (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4136995) (.fork (leaf 4137123) (leaf 18322096168)))) (.fork (.fork (leaf 19932708904) (leaf 20738015272)) (.fork (leaf 21543321640) (.fork (leaf 22348628008) (leaf 23690805288))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24764547112) (leaf 25569853480)) (.fork (leaf 28925296680) (leaf 30133256232))) (.fork (.fork (leaf 30670127144) (leaf 30938562600)) (.fork (leaf 31072780328) (.fork (leaf 31475433512) (leaf 33891352616))))) (.fork (.fork (.fork (leaf 34294005800) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 20738064430))) (.fork (.fork (leaf 21543370798) (leaf 22482894894)) (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 25569902638)))))) (.fork (.fork (.fork (.fork (leaf 27448950830) (leaf 28522692654)) (.fork (leaf 30133305390) (leaf 30670176302))) (.fork (.fork (leaf 30938611758) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 20335460404))))) (.fork (.fork (.fork (leaf 20872331316) (leaf 21543419956)) (.fork (leaf 22885597236) (leaf 23690903604))) (.fork (.fork (leaf 24764645428) (leaf 25569951796)) (.fork (leaf 27448999988) (.fork (leaf 28522741812) (leaf 30133354548))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 33891450932) (leaf 18322210870))) (.fork (.fork (leaf 19932823606) (leaf 21543436342)) (.fork (leaf 22348742710) (.fork (leaf 23690919990) (leaf 24764661814))))) (.fork (.fork (.fork (leaf 25569968182) (leaf 28522758198)) (.fork (leaf 28925411382) (leaf 30133370934))) (.fork (.fork (leaf 30670241846) (leaf 30938677302)) (.fork (leaf 33891467318) (.fork (leaf 17516986432) (leaf 18322292800)))))) (.fork (.fork (.fork (.fork (leaf 19932905536) (leaf 20201340992)) (.fork (leaf 20738211904) (leaf 21543518272))) (.fork (.fork (leaf 22348824640) (leaf 22885695552)) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25570050112))))) (.fork (.fork (.fork (leaf 27449098304) (leaf 28522840128)) (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 30938759232)))) (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 33891549248) (.fork (leaf 2236483) (leaf 2236611)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2531395) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2728003)) (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 3022915))))) (.fork (.fork (.fork (leaf 3023043) (leaf 3350723)) (.fork (leaf 3481795) (leaf 3530819))) (.fork (.fork (leaf 3530947) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743811) (leaf 3743939)))))) (.fork (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 4137027) (leaf 4137155))) (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 20872495176))))) (.fork (.fork (.fork (leaf 21543583816) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 25570115656) (leaf 27449163848)))) (.fork (.fork (leaf 28522905672) (leaf 28925558856)) (.fork (leaf 30133518408) (.fork (leaf 30938824776) (leaf 33891614792))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 23691100236)) (.fork (leaf 24764842060) (leaf 30133551180))) (.fork (.fork (leaf 33891647564) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20738326606) (leaf 21543632974))))) (.fork (.fork (.fork (leaf 22348939342) (leaf 23691116622)) (.fork (leaf 24764858446) (leaf 25570164814))) (.fork (.fork (leaf 28522954830) (leaf 30133567566)) (.fork (leaf 30670438478) (.fork (leaf 30938873934) (leaf 33891663950)))))) (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 22348988500))) (.fork (.fork (leaf 24764907604) (leaf 28523003988)) (.fork (leaf 28925657172) (.fork (leaf 30133616724) (leaf 30670487636))))) (.fork (.fork (.fork (leaf 30938923092) (leaf 31073140820)) (.fork (leaf 33891713108) (.fork (leaf 18322473046) (leaf 21543698518)))) (.fork (.fork (leaf 24764923990) (leaf 25570230358)) (.fork (leaf 28523020374) (.fork (leaf 30133633110) (leaf 30938939478))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [31289353161211282100225,30403909419284944162819,43893531317140859200334999466348549,29856974738307892275596510602104839,29856945013238511299420266272559116,43974660955555465882030788471492630,252573765106094788093570493781053444120,2795589178279578608743152335584827031729545696354209435678,42512821916204311943080085215842335,180786690887057399443871323876139208736,3763488851832612090560235606118,180786690887057399443871356862830219368,4536095224758256227553485590633,32886730854116157514563312765433374896712696565869,244588337056218249979893738302204186736,25151990491887668129870123727786098,180786690877151461277949113996616962174,281815159094122286975633414628268478594,334986226591506927531424742891830644867,43567269502090665129625028923592869,252573765581478272060221599536183152819,196739373710084838716613996437802586342,244597423595527730689204753130610757867,233962301535226727747133575536386150637,180786691055414826934773596026428461294,180786691055414826935007800800579948784,180786691055417244786286724495748370674,34400878286054996355003299541553403,139864740092,145237709053,3644650234838908657026756776190,281815159004971260743622292214492958976,3644650234838908665822849798401,24989711405599679413259709092335875,147387617540,42269670743487100654289191162679559,29856974738307892383682901658997000,139865002252,149533528333,146311647502,146312696079,142013272336,3644632100508856551023087980819,42918648374063510722972253082226965,3288099320137791868688260272406,3288099321908733349556975440151,3268289863133344097525284802840,26854801702185222375792807223038234,28337441763843861025052,10397551317006367000822953176407099044461141174114772586784,233962301564917945434128989302559871265,3169281252668872079474821173538,212692057335377215059369014070321615139,3624840776063483376198047174954,196739373700178900550691733777695379756,25962128087993308903481781278216495,26936109646286007343011323707789637,43162096766047774152942870219264330,24990355211791360284353322327609688,24990355211806855621439434022064473,244597423605431251298635693903765213530,220668398865760987745790957904384790876,43242750948432238402841872903016798,271179793743935201531046476141237637510,4199373111202938668743448072583,110464673197604256762952434623338472676417179784050286188654687557745638710710162735562039348693602696,13551206772314454314460495796724494225913480970822320698581649804072947613660295477569777952133513,127415866314672600269679539655287059797542170504570618418565648772041063803984028796801396451695956364,127415866314672600269679539655066203914444872463372706230972783957562628316874576427036195676534378893,29856945013239396743135804331037070,29856945013238511299349896722157967,25962742157029449907476413765652882,25962722349988821341376621411570069,244597423605431250413191978365706736024,2911758290802637286683556647321,38332820853852479290089322445896864344232258855303230441287507072700674475716211966762530725240464444195674296731,297767761025218769955777781656116531616,180786691213871151963536491380830638497,40891863459700451058728490971697571,25962603507745050016945418124431781,289791500822561956476607493682885169574,311059148824479106845913790120268009895,36348603640774365979220955191316905,34887794776707811614253449079099819,244597423605431251003163465779297948077,7405832655303098032840251780702353120066325922972034339247,42594189297145527381072347183255985,35374632025900666463176820036080051,24015016763624158979734246875468214,212692057483966287548203083734434746808,29856974723800339286011030179058105,212692057454238801643915383324452229563,18590801185190351540093157620774957172787533250719829736723735808041619489141352757696892945076668,44542568424457712653901311507501502,196739374274643526250824655292182172096,41945152189828673927506035142103489,220668399459952862018772237913366630851,2733473160643470340087429075396,204715715923870748239973569215937515974,4555904682500627811459051950535,30830530399281991810323858977591754,22068856289649153511788581906420172,1481023850745188219424541034165966853116367,3268289863133308068728265839056,18323802805700237779793779907503763158462195185425248140480355607063842023418772688944022684209619,24502874146735860711267074377716180,14118578328730946055078580923482457432838120657035587999647117441663846938288136606086316075553239,4679299420635888437513120617063625982143229565229477755418938140361390536948821447129210549773452061463581144,1481023850745307100354381416260042962178521,17956680033901331359403847010320972231157841072814440765622001268960089636256916632914973260550618,26936099741556029352577140663914973,1644360053834124834132871930343372253204958,4199373112531194322840518398433,42350324925871564904188193846432226,42674843479529991630971349867008483,41701287818554711450621881805279716,42025806372213138177405037825855973,41701525532058245126122195164402150,42837340469862738669863241236419047,42999599746691952033254819246707176,43162591934802553608735312398389737,5189572799381311270169442849258,5130151677495613016974284886507,5288608002524141692161372787180,42675318935560134062768136188400109,43486615319706200879726026239840750,18090179223646388239531824408391468395927524378292489243767397931208286740911515128785261205950959,17956680033901331359382135551755871388764855345645198445645707830719398008050225094408826075517424,18624175982626615760130579834933856424578200508881652436254158333163841672356675266291001727685105,18357177603136501999831202121662662410252862443587070840010778132186064206634095197538131466818034,18290428008263973559778069151909964749064513654432667760926226520182311468410141718856061086634483,18423927198009030439927758008545561756227182687079958559047916620671200201271431753232496217068020,44623698062872319335597100512645621,45110475893359959425771834543510006,45434994447018386152554990564086263,138791064056,138791326201,138792374778,138791195131,138790015484,138790539773,138791588350,138791850495]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5330160198479076426647821740209019749685638457065161909763115364709227203568566694699069898787922874557420057530258017987149597383003701275437858509942833703229611345944862770543707668915717033134896477491137596193104174677102039097816023110127369918240519350727184193734441087111400706447440022490747504451189895368704972569469942464421883920922311135772993283863664484533153135163927468862513453844708015446892647861949713527572153375949376053774470407992259117851822109527124104829371611138752816167018922223256984213700584601557645433519604080426357251427887013762574013998167610999632951020663659605341326640946590129815924018937972187663044546224503435436686453858637268193912266757067585849492158792799748228072932124728278363497677256308038773850955896439355054216625949852154056539847117162224082497417402256688226143475950855386197393195723569223775431259085272305529245270634927238262963857328582809764499909496974505336329907195241319538088455405262155201223718095279258999274594188359415470742385611106188674737056825311860434922513283169033344435583217348568740794507979863418919704876331575268143134451970715938288222731198881520811288233579590746248792241378888351131177156722348937927293843570615688891037097472873602148852235686805323622908981142183739883953452031904759600658293151827231798137987520353685201525463609332245994031652400270450951070263424014486483783343044076257898773098666752991281338305958728568789653750016424037859200501922388795764713307395823463960890377052700876019980492476554767538951216827991325520796852512640196581923988431114180080916291358525178020735663205649275048593614631511814395849723040291241391906638467101878806466937114238928331017927527341336285645957336420850495621095937414306503946512407435822298071017121781436628851151712563261894610915845927071928096848252322883541653301180840906359586194275711897871727220619527020957350721348970853874188664299422197870384548239183910370232082278852054780013386693061980009948037782506578487906688556454225530634396306447936557793316885987284277180741896725892582451867792295265283275419787719649304398431619060848857350654303349886306689075749299679546343040202768955390111774570816046972941919557242886469524883226332775621369392432995292586158226145341371050878285558798411316452974952410109153614701936422551629844259384891224966736704028964794852139711811560362022479343685145578647076800641403106528512672545832920952901263426732206009954707473215385878812149325477982736377527578057891000670815374378491750522353268160802561011698182487379470413040937964476082793797280406528900211806095219485575998453852274198939681328102954052054544035929780030949339017056825759144641805537556706339962756068762879236109836520033630822171633608481668269738875790317789886686414139164502143761473731092224308083300479735332197483678299064656457399562465256035299572784254371057825565949201779391710913145779627828869151306011881247008553809767903241187212651863937944121299568904156389246600521371131507772195498981804244130537426330569986021570782206902693112804337912089021554883028967095156214087126267205345646181044895133668654202750553578586899788170837936262188727073553461435937556696049405871311241898808157438909711008871328149862828576993622139500272123949601607089712700653435802635431291793837547659719608477479202842725949777316781629382948060662440779948676001412427189679599066100810487067879442481470062921556553855123187732335628424073761641514385491110397902)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [138791981568,138792112641,138792243714,138793161219,41944676733798531495709248820711940,41944914447302065171209562179834373,139867361798,139863953928,139865526793,139865788938,42269195287456958222492404841288203,5159862238438462143571863867916,145238495757,145239020046,145236922895,145238626832,145238757905,145238888978,18056804426210124019494402194232569144136857120130666544236975406086064557696192620191152423342611,18056804426210124019516113652797669986529842847299908864213268844326756185902884158697299608375828,44218049870799285927118155486925335,140938351129,140939923994,140940448283,42593713841115384949275560861864476,142011306525,142013010462,142013207071,142014452256,42918232394773811676058716882440737,42918707850803954107855503203832354,143087669795,143085048356,143084982822,143085179431,143086752296,143086948905,143087014442,43242988661935772078342186262139435,144158790188,144159576621,144160100911,144160363056,5318318563466990818758951768625,147384472114,147385389619,147384996404,147386044981,147385913910,148458672696,148458738233,148459786810,148460048955,18457301995445294659943468764139360165624864218072538938602045707552730756280062723320457814643260,44867086978116139380684467528077885,149531955774,150607008320,150605697601,150606221891,18724300374935408420242846477410554179950202283367120534845425908530508222002642792073328075510341,42269848960903835281478738002481734,42594367514562262008261894023057991,43243404621879115461828206064210504,127616597381139409817474135336864092745,42188976845453308407842385458303562,41945587930209488362755018442871371,43162037289307330768059620097659468,8762595218031459531729805416698445,8762595218031459531729811590746702,42269611266746657269405941041074767,43567685481380364176538565123379792,127614650230198544068040666104337928785,44217594224227918884573400583508562,44542112777886345611356556604084819,45191149885203199064922868645237332,45515668438861625791706024665813589,44461220852975272587126889360790102,45435014256477161523720047385776727,34401264526974030852492955592594008,3169281252668908110470863393369,1654200045448541786433165990811095486561704220071084069651080298348748487995641537789279375963,26936753373896771997326899487871580,127415866314672600269701777164616559740348330896398227871461993493005238008823092268665147026179658334,30830976061325863755319075576124000,24014917728421016185349848862823009,3169281252668908119266956415586,3169281252668872081673844429411,4437086614293784211702045217381,4437086614293820249297304687207,30830500677841897104213320446415464,3763492480381300689683561189993,3644650234838872628229737812586,2674044787859293618926168248939,3941850147122770305940413682285,3307889435804919377075756274286,3307908778618033211142551573103,3466384448673483194015612342896,3704068939906147500674024936049,2931567749578026538715247284850,2931509719957967308410813944435,216680227991626146631373964474400739956,3347527697054273456135469601397,3684254645279851767947855532662,3565412399737351657696087249528,4575714142308998702820923478649,215350837716757361802056456785755214458,3288099321908733349558586053244,4555904681762703998716461060734,4555904683533645479585176228479,4575714142308998702820921643648,4575714142308980677426222142082,4199315081582879438439014732419,4199373110022220940639400628868,4199373111202938668743985861253,4595523601084369933857033032327,3406956072347351475513652417160,3090043417567351111140193866377,2733473164185317266431576445578,4437086614293820240499064181387,4437086614293820249297305211532,4437086614293820249295157203597,3307908780684086572791647113872,3149471793893482829642153792145,4555904683533591429792578015890,4555904683533645479586786841235,2931567748397308810611199840918,4496476307207549781085215986327,4476666848432160529054062219928,24014927634359182107612508970029722,28559851265248772635984480359682715,25962603507745050016945418124923548,26936159182022499016046890506031773,29856974723800339592255804840252062,29856974723799454148540266781774495,36348603640773775629365205426770592,4437085405367964597072870511265,24015492193046716318271363349615267,29858083935000943687647064321692324,28559851261624356414445016544875173,1269232338501753784280145374108639786889889920920588967,4549711394572603867728902718383357571207631529,354244615838900883189965544579389297323,13584581569750718534479825496940069404187444526446424807160357039708292006842976468580575553819309,220660853759855111717377115745044271790,1481023850745019859579198114395175669469873,3288206918668078472369946366642,244588337076039802588235633709470487220,252563705030931376126233574522846286518,147921341859513335967750028487633889859395596680644424721296331609578036885522037655919894940246119096,666203901988619735557019717746520713321499063692737156887372569959247082479038626808441983092637451060856504059466428,354247131342993247830427383323773178558,29856974723800339718400574870819519,233962301564917944548451073376853660352,37484418632984506334753980345160386,303081428020921273522829946884962128581,2232718262727535834929870750845359143368946414931367322373863911153275260297534607108415722183,2814898823222011153470953464510555282019016,30830530399283615249872336041448138,37321812696675042628810070742700748,163707363415856724000925370810305104239307542401743,25962752096817538778957488199832272,4679299420635888449750256900722956233466968002919485503730068468990550572594307087751853700069808858288657108,25962752094399687139712835882324694,29856974723799453788188524111499994,41378641290188386404907991969534684,26773880095735248403402004212552413,55660805509654696436816868863805648613869297501200990381335310990289408737,30830530399283615249887734573470434,571203542558079628066808980608603965861544127536645002964765879442583229838116102450166111710639783711461,571203542558091850282363356575149656023343452786801483815788347212083805779885430557764959689142096663270,233962301564954213651349218352329396967,233962301564917945138872997732151694057,334986226650931676194563843172215821035,34401264526975211570229864594412269,149835186243698471401739014958583846014697918631059896425734680836325237956591792135629111160742646510,8141604095638547892120304075643675190909192072249525736180,3211666673355196804509224523548354820213674742,5620408538847735341439116704470729969573630712,2068999877609126981555367684919829447742201,297767761025218769217853953518480036602,28559851265248772599960081387229948,5665069926916418109239340080740348069509665536,26286993318060046824709804441834241,204715715834672574343773432228915319554,204715715923870747649659740058528387843,36997412994932088985341109347816197,3288099320875715681430851162886,43486476661956663344217073532375815,34238985495089327422093531833013000,37159860451945310204367207345001226,233962301564951795799709984695933473549,4679299420635888437523068538978777225859054224110208039448793282189078916819525682815689743593104759644001039,369546073282943220349425811689477051154,3027317444893302139413638432028284020658963,334985658634516796935778865867843703572,303084186616800300898129499820508058389,233962301564937288689946671139265155862,15553694618490307687163548776231289925721954814156867313761970470569096460500339332787727480951580,25962752021862809779247380339626781,27748455804794756830026510030836511,751327671079381300143742187551609514912241527158018848,36348613619248819002193903611188002,29856974723799896564089489206973220,34401264547527393225536329593557797,303082807254484882779267842521732223783,180786690887019922300633359198328099625,24014927634359181999515117696553771,36348613619248819020208301852234540,5268825141150053860269454463792,7405832655303098032860191660972618321080153553078332101425,4575714142308980684023291908915,212686621649564749309512009602494141237,40891873363221060705815666282468151,2931567749430452586125570872121,168821191800840131848027118312841203506587338117948,334986226650931676047007904981048890174,2572472061417549908741420887873840028092881908104357366451292436785312314337728823809162308398902585610803304935824331584,36348603708474949747400941826478914,334986226591506925169971285479365808963,45369566012941067332081209739846446866816289816916336156483724387395723475840944818802081110957819628142925131588757361300294,233962301564917944548577176378059789127,2901980534962489597410538748409165874565960,36997412993724048717548217946084170,1101580562813995810944637451361241067216883550266102605,29856974723799896564157659196330831,297767842768954025997386648549674226514,3049099504547007381474554782094345973371731,204715715923871956575443308296081642327,30830530399283615051696364278158169,30830520495764334128664042811560794,2814859607345103689718300023759741516878685,115652977957313044892605071307227829087,22149629363850876538249941233472353,18323802805700237779793779907503774678400216289392058034979700926727047562909054735823985766339427,233962301535226727747097546739365712740,2814859607507293618933214021940750292456293,271182714529760371142857923549102609255,446096283949101959950209898,271182714529760371142984030935738749804,353583896776798888393265819896591225710,11683460271360928952060639893885809,52093929536524157817718,28559851247114885305742838762869625,7847311080477194340112942255050740625309284784678437131131,2814898825899734948486219871193763530478460,28559851264039846780347651235779454,7405832655303098032851550218666524904986062293192180732800,289791500574969112473386983034631885698,135574229891,7258713083013303670230472422430194903333420135508447859590,128983942544662694295178733459481759675131256476555,22068687926168621525962682699879308,24014917722375353907459193165091726,269408099157023010857464874322448136472502234062623632,285803329829580036330057194135986017170,36347989618887069809970807240135572,121319087369427989526499044688662689905019254313878,4437085413632196007489959269271,676054403537718355360089506304980589646723441360576699821430992153528462768409660991027088769085810185600814620906395,18724300374935408420249180182547356355134104276949888794262702368526425717397946377267794516939677,7405832655303098032862185503273322958962461807224272720798,29856945013239396436858044321010591,676054403537718355360089477775038486526493140832763270383161764267215383878211985544519656919403015259349123387134881,271179793743946081863423007803809993634,353583409474005653651944407841330336675,24015403000916416018380011912565670,34401264547528721391100839246730152,29856945013238510993142506262533033,354244615769565360657607717522465985451,36348613544293647100473243922863021,134472423808343525672186717381100637300792832267182,4679299420635688139839639599760199540130488479353062712581501105751447129483863864315373320138590229537264560,29856964832369726425382651124257714,37484418605178179447921781963690933,24014927634359181999515119844037559,25962752021862366931282223063634873,34401432907372293315395946845311932,18423927198009030439927758781595087302658775482845204596721297163599076122286417891088697894933438,3644650234838872628229469377472,24015403004544226548935222699987906,13046170502201543743410023302569245081415803335084165370821,289791500624483086086589599843102626759,311059148814575586531792921486783288265,353584951580955029456525739244800512971,24014927625896258540359344638301133,22068856289649154070303106226590673,24503042583960572545713158968775634,252563705030939839788697532302248219603,13470597561009394634285155913795290681643144148,37321961263987309521768161523143638,13317583190260604774180447783668875389862106461151843210916976838730514541120396399827705292952535,15553694618490307650110080220290104099170124968964652490777210262863106002402181183095799298954200,697754600885477211883748728502318361967122275038712682931596858330,25962742190879372838656238180144092,24015403004543193405155310282773469,196730287180676464602305767809564775390,4437086614293820233901189403615,334985658654325046490110490913550373856,24014897915335315691232747059418082,24014917722376239405217926751720419,334986226591504509679515244874985903077,4555904683533627465186666746855,18724300374935408420242846477410565699888223387333930429344771228193713761492924838953291157640169,163707095806951563424863613256766459896982276576236,348267877318712142683245419468543038446,351586159847331051444157930458828608495,1654200045448541786433166112145668042764307136058813325061357623940622741349533264262229169136,84329853010420689094811293677869930657919066881124399415465471570692376294580456045796207860143311038836998968307,281815159004973679185611412434631169013,4679299420635888453825822644442180694268935151653273085156637243558652691312605054965901721966577432520070134,34401432944848993723449451261203447,212686864563100137711684613937781183480,180786691055417244786286724494137725945,251163716889986576112412435775881608242421800091708325693530518586781738289567277494342653,5120479056109269665642149155839]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 29089795722025652553725741913788819869769876777337095257256382856902519928788612494977804420036233291474318613929733339820038630773588830231337379560600354251289914180921331498651547109738259435791174300438071001225679338480531472555759749015605545244749997223740383831759408356845570291261656812748246334789354773952033743745832430707380658455115722056428346706772222222286743579657479749847693091576518158919124392848138493343035455073640705847573083175010759163261725703815261447408992052775644646959803045441479226671755716569270483014092685285273941591338360588148502113878336777689853487009686483888916646197096651726540315230389189131646328651112526441266176977498829634605169916655206633191134342978534640758998909282849495145133929225094411267095741199750751530970234538142034335953798100807517328465808789812304506888019505975281306555736792801639400707616958207232361972327952472263458677145120011286638914441496950957410419601345499955693027748390371698664922445410526519872097877957623472283699066155998664990735773948160870152993177712073145303554505202760047443194919681589037451454012016063502716233037593047512946669626773335648368436936506195233550870502167510718151899909888582939160944629718979747675350419400449492162528843770023788676610687430403533437610148066528620665331912184537613560513907680098949821114068854606857601284203119378345549551061547243486442812342354542639605662943877986071363127347864187715195508197547180075927652333072415599167957935004381985638562067917039328479532356597617122429079696045694510807880376417378712180917927847181399526870119531089338950299943825072934028110121792943928297986108531097477518898649527325640508977890379217508851907064406715834059866085951061052694606009287599450097309668873624294464288972001144692999593311720949578239635844943047677421654869019738423942509576290664355505595601571197698824964473407588965491502782537389134256743837761453429676507163095923490648002908394708661113029183643698980879905050718302603514148198129112005524855207058214351750403165942881926577919949008574742360258499797649404152111523729799749076066180985793892196710299884899654875631270619246188768159826109842309395454641810672971903381824091117683719862715466608958563848912444007420046905025327747180101932246959594408140536925737405011949227216810783732196797013076557908755377244629678923177414199824728910776847887416239339401205941738949614958453839476767130898510405934499010589513603608650434668998941042395099683762829373397460486485690582261035593630496494046037508503763204362068744028826641804700754157596741228001097944583217893244513358063977386926723559834989830870999783257575738853452456721275156652825926325938363058782897700157443745880876375629379755120812813186376645761259346630215875877986055008604195017792489257372636664392102811890176296959074687161153892890870993536406930986924741069180336497716173917569042510444029902372530759867932800792031108846765403286084524465356890367500780873626484548288207648158151860486722448239360911577346769876987604015137732122828755742659752579454174420466985026345710095467547930170520509082262972291425434119448350894034168286687225611170417947863162162161659707835794133812013090065410350969669655974632473342152205098314968067772476942210989409242926163494114987875897469305745760825410051644936058598003799259222648124697560792945064792634720957962529062239297363777225227822391651912028611564181274147243684084672022511561679118971439536077931702461262018997056838839568957543630261829383581901487719732559056010925601779790886523639123431351497252461644117383795658371336860288307576864060507650775774035661988967747955756995668184037533337878997662580407144156024121323354998111744969042478945496390891891703891616048456658100915435628312634029884149583446022001144027173314122680025762114277459207858243310423525878049598317741077565371373960846267743854988538796869284963696263887344480026300997454776092374428221417466219563306476195396780466686250976667724973835468608955180636055839112274290924554727091660463379107527716976407381992050447281915389364234258286692155563091411985948657740705737677888499208711895582429724048370400578793915812657020061044763792428452171806849857861867039269094823396846204597499264584066827815026)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [233962301564917944991317048532981879811,220660610242190476886619678899851105285,26167211596150190990314699109682851093104429632973590339425338189780046694751117284362,285799435458380908067667400713003308044,334986226650931677965757552016664302605,162184233775764140360870569237741704209,25962752021862366931282220647486483,24014917728421016149312254945530901,29856964820279730161315023364264983,281815159173344404860799690075618579480,36348613544294680064089377620136986,233962301564917944548451073376585028635,204715715834672573900997489475398571036,37971087502988172222401559665480733,22068687851210498055109441380160543,334986226591490000208712833665045632032,180786690887019922300471196623978009633,233962301564954213651331188547771995170,26449272401929003310474641363014691,334986226591506927531406708697816896549,204715715923871956427869355706405229606,36348613544294975410161736666747951,61873882743089940253562598620828544181005100395953135930479691,4437086614293820249295156974669,28559851261621995177147189905331279,289791500822568000662839593871653606480,40891873363221060489669272447751252,34401264523347696187571032771794013,666178500078648016661749103677112400132296945298358210326017641205060231298861137389369945170077170816339727195083871,25962603507745050016945418124694624,34400759437766595860423767918646369,25962445012732919394957818661868644,25151990531790484444605299572282469,2896650335486922270927977336381814061732966,271180036964461581656322212317681587303,3050580465614582504431130121323,1595459957349382108992000183049648198050710214917854322,30830530399281401352353118770599030,25962722349988821197254835191977080,233962301564951795799691970297425532025,314022468434759510344411729476787112707950664542738440045215933454813222184511325964124112824871449652937554412475514,372204529363633854591404245344308794491,25962752021862662079191798046823548,25962742176372263021310480560952445,5620277838513471104152997434859958932336874622,29856974723799896546075090159703167,28559851265248772599962280142050433,334986226591506929155026502343768937602,108522919622030053440327145801453797399948200875146,180786691055414826935007816193742738571,108522919801719746289646959120752280829145167008918,26936109651121710621469832621757600,359054658098656165780100264,8440646110386021279024028765236107317106660583666629638340184470391546186451761896682191639355008260208366761,271182714549567408672370972777689912491,271177440578339363776039418811367199917,54455112777958980424878,15553694618490307650110080220290107390179239611376736800715575377564115967873912450255525996172464,21905774902143333542426947486848177,26286993318060046896774012997833907,203386325559850936588295129537867519156,36835133924361464179372770690438325,3288105366537777359709937374392,29856964834787577542123979121661115,4437086614293658086721343984831,24014917728421016149312249308353729,3644649025913052998207131882691,29856974723800044120027680372987076,5199430377267353556949168985285,5546266388730122256313482351814,5427395123654208079483262866631,5397655544949697129464526443720,5556111869978225804651614344393,5516497788721093635854842369226,5149944211604387308210647143627,5120233650661538181613068162253,5159816296010221388152397010127,5278658539781617894542712935632,36348603708474949819458535864702163,34401264547528721337057643718284500,40891873363220764783220973956240597,2931508511032147689380639904982,15577564092362419610404890259657944,4679299420635888449750258115068894045430353395127065454563828950884045132334636305938221360816742022987158745,571203542558091851776154406826532853838477156454659850697795898107294854147186554600399058514915394884826,22068687872975737888951016173573339,134470283181828375572295091227501732881684960416989,19983776343622017019636671540078572498660529374,4536115777825355249546074100959,134471621232004079086357480066169190704659286234336,154935588196014866245134933362871067735582265742561,81323718504470182563112758513979579262878193218521749980960139127131148764211828721102734803866781974589287732450,993848156205877428237179536917616913653569662451258595,82523071487762040250311901723926879312869434231717545139513878396977408163882859991361076020759446384667408241892,10293792992105999044107790446825114309673680348211213702512926167911524337747471025203762470784222930869458150,32887310717063413337113088666322112093838343509223,904032306555553959088324001302066028440681432274408680,6794604315927633450776279633827625209982678424247710827861520495023339,25802961178857866789517300002153441298108978350651314179190623362954002141275140691180,43829788191502278694125,330041766593454182076880110,27422946905149825990960749471700207,26773830569670458128924066040616176,26773830569670458164952863059580145,8762595218031459423623622881809650,8762981469831269181649889574098163,42269591506855611425834572349281524,43567665721489318332967196431586549,8511596062154764355224503452674184970804045252605079010256191792742733924922655646696227251721464,4199335635830786269336103490809,5665069926916418109239340080740348067630388474,676054403537718355360089506306474380608039262908046833560002981867280293756701224911972771291315255802377992348931323,904032306555553959089622243893470187244126433871926524,54640135883517718326744415642749786405822301176392565584401661,83125069013446640569467936368169786551047452234862552540402977009990438978504015557022681898330229598049454822654,676029001627746631543037404284876860086141791953948122246383809134007211883081516439583805518108934725747343528334591,13046170502201543743410023302569245081415803335084165141760,13247426711676105536546806583214362573616026888,82528319021554951882727040307893722574271128268392671265894090487709305944882527065936502228405494628184253568265,45435123210918425233692675259766027,233962301564937288689874613543615075596,135573312790,122688410903,26773880087272767395863820668867864,36348603708474949585266953704740121,233962301564937288689856594746522211611,388070205934956382462776606,34401264581377316174745946485429541,84332000103643210921976322572528895153755744296699936968682797715125725214269709324052011480452712297982757213478,200727545010089186199406317931283911975,3495972896744041673226151105832,271180036964461581656322210144965104939,2703710616775713404783830340909,5457522664087674676441311870621855043793149414199051582226524941246816642995199770501945116013772625564564257341048395056,8511596062154764355237170310875460051428341490943478845024671358768340093653052675492563445650737,147921341859513335967838956812168148685960961176042098193830284905342355126542231185105523202496959794,1742360707242513646214793952349526608876853,8511596062154764355237169868961479443671953739422268514221007409462678811471137216998569706820918,8511596062154764355233552470708363105549779770987854156672739368401274443229010066556848865580343,8511596062154764355244409304371419762661890577073546295744988084118423769357171241148863352444216,8511596062154764355244408641385876484672040087147284837495173172533716652783486382305076100764985,8511596062154764355233551808086793920321354897661957347904256671747538826026819625992316160349498,1030352308396731108686021603841859970230961691970293447748240404907854360642991613067379806063053695915323,8440646110386021279024028765325041069395102420948592634716779065868538156705505051765934413447335914699789628,8511596062154764355242598727706988379984396893986324914560795716626914756717133262788570689082685,8511596062155250044702260747160559014458712324456091252687801036699140246642434021459152958166334,8511596062155250044702259422025260430670465136982965695498914166086217589928215430254501988701503,4595523601084369933840924710208,30402270073831914116417,1039013191181001508204238747767911080042578017855222193645205224347215578685199306963441718594,1039013191181001508204238747771202491112419834960852048833780262404458077683752151344195605827,8440646110386021279024028765325035641640919421751932154826856783622857534674973849864495063873085543771837764,8440646110386021279024028765325041070057670070240486758310515628647132600140811513094291522742938240184522053,1039013191181075619669449060858407908137031315937481873115546178655007532972350099307520103750,1039013191181075625097203243857604568616921238219727553737576709856908972321924349678448055623,8511596062154764355226314360595481050350993959577704022859763348400275008592438068497827850917192,8511596062154885794284966435175933899667360214067406420361089562598610113476658372655389696628041,8511596062154885794284967760311232483455607401540531977549976433211532770190876963860040666092874,8440646110386021279024028765273166214079352414690726957026623445928867647010604540404614525107393158105830731,8367254154674338974356194685947610741715868886213667652056315898442926371744513484471764632135555443155572044,8367254154674338974356194685962436652929554975490157201608051488347159967652391248170202823356835867027608909,576292673443123111505450083951837087301034904331400230246362469430161249653742522846075101821794777758366832158872910,8440646110386021274949956812656068898072918401164975539202359310297422135064619332159159847629266765721670991,8440646110386021279024028765325040164769405254415815888068458685494258053033749851449027855184960852878464336,8477342088241862431357945805002639288539165403991536157533158652137095859562823986944592649747793172318688593,36673023200336669751432079271695698,2069082299643335183399969983785124686075219,5457581773409925127098230864953509298581704775924453468147187539624223037757903765354103978674963708850496890708033049940,8367254154674338974356194685969836490138269605359608992842873032741496261380376839884816025780648168554796374,68544546035092184877925946867464989464585594089848133756908041080580028615329481387011700862762011875429914809687,102285481304,34401264526974473574346326309705050,180786691213895330479568463007444112731,1481004571746467187767210688394810408146269,13202983128245516506623520665225158532456879455,343610791852814515578132974900399412576,82523071487762040083437920509756033674697016024207749643028406013567539837825512298471327972332613917155445478753,33103031856012343559264983847802210,10073617124970952158622792302475243744782386494094332505014677259922025779193307541701315135852194902693156195,23775104400085637417337877548323009409272878437,26936278024267008336379222115620198,107068917050392679301532393703595452629975221619585174166672746,66696020751470984332238641286424865389959195665997090630243691,676029001627746632363523395933026421173993340366474013099383398974729019252130071421941310105277900930022087393318252,886073736688699761215382103300870712336771518491104622,303082807224774321836418643356385809775,147921341859513335967735207100211513383090370479920900584781147463836780208282438283931127791498073456,5120677323338031513768032310645,1547629767828249142551650113984316471357752803625899386,1287202231928277182200142455520274339261030427176408445,244588336937356663247773416458397586816,82523071487762040083437914542787978441341305987857664935198664959617797559733987817689723433649575142865410495873,213346448285699800662161996189672772994,68544546035092184877925946867404244001900505982794831774821809772440621703270677162980133806986148762179080852867,4437085405367838472092169278853,8367254154674338974356194685962431224512548192695107991489107570273864826109960276351908644626193261928158599,180786690877116401986188154424785016200,229281494487955963857467777070752545433832307772096585761220439817389868109061425923134866,20562278058383626725083018288868912210725344664,68036078241487473874330,229281555226003432768764940287491149018382689150966614814379828571145931419063018894955952,13069553016108145421673758550873928084239013380840237405640,229274754943608544642850655522119467218570031221117173576379493167448186338693868815488461,758614162296835768794181727768825194018793486784622602361222829521,1878274002845335263160804873297043240099862173763802057676409814760479313720276839213795153368,417057184194005317190180205294213257048803197726880298335712383151463892882926,3942906102701884818696760818295530784591817207690862964409985565098650398133327359]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 311235407353846124292170016805861215780471960141292244984704167938080013457968867864905544126541718830397628606129871238374057219459467642219228373351468821978121281215590372536273141475140067827418467141710233816012447186447896926438831881438425823251237415762948051340728270709528715045217670802039165596488819834655240117403591481882595485052078157547620931079492821455440597601483677984106916218814181071238219085048304308723728373628750190942233433698438602191458531182197532937942115032671541807190087598591292245938907532093372307661940395277190408931748608213623388926025338376725336996616131370652087366699374988841301938239146107046794109197228140057235314165474742492035295629951018633357813767867953361899191169288285271174457785373997108195705141903516443384280195002826023991076372988570579568038758516350885647252298291876565293625626262109215433194388939512548583484254214470660425279321033230960047807512993055028621268246028585803934851500827195503905006828339490191549423084487769926900821051706966142813781488095516284696481011660135603976908128279612081875345982574165150036950217037999397843128944257103023067601586685750125543944172704851406286257899740687561267727233906362273553068664423394966448697078588011756746500016258759463086994334732193688116675357528960425293397359678777496554000614856185533908006921174956928172239951185670442549579934049000859606100010130459314698417785208445290018579315171287731631112318866588012605058974704247528953968123979781197014396608297871661859380254380971420680543493413991028706548216765213995509164374380841476687898306374836343563696494661032472190127582600140148387102533967324126130435247950691244971937560739699356778281945855528206366942843698541183323053933159329215206418027527567436664147851647165735844015810400174249059608641810807466987675771029879469972983080329334683829792490636205805646663763696659651145229832387845579465334458566973579379129912459311988244987466851475086288499495766701105194352481975441389150484965729450154578765130584851021064045349805782355398563860603981167835590368347162717171703543486905535826128794572671424038518161583375438502724845221430903054496102367842990071482953235373394034391075302663843404531410124474953674872114843758432338465421601643875581596410564714823952711243883714138574044128059364543471151335173771017019682742071013165815882490471038901754512231382695295855681886833339531457870839983785640274478642868951972715807816183006076052437525555824317189762996420614371151738209950207535092305641027255869251364855855416952613800807159048868841232071641173358626013587151692632821549087582418261904781554331652331582160366093470754229943939391771609337951525611885434498640028009735990858229097360086774909858643940971906183639294048274570974974445946398729977251128283128275678907849959456953000502199621555830374766006757996565961812238368153759638040496044812376898860805752027054867898794151061337262918124144800614991444533612398553771249603906680670742768502020282268885936641631157556146975285416264763873194134714635712161781228321378754312361815795531275908656569672347823455908964106667165042900327648402919631925017673456666249043083221846853569305520698829970902688807529950033607877753627736794616565934327289913834406223791867728133455777923424779251051366576189771336007635663702814854117737679517351392933945553561820730815481781922014685066275542000619030719193236152067708887631396039661295799767492477113732438137080531034956081429308586853455615236908029170817064999169858322803722213060717666473180195427192317117299636863353449345104212325696992801319435828665375850187102871420801136539802477667298250813410344528327672789249873383960468929499780423269139328962869071606095881187659547090670016541672516993011628595411794896384780436680349259101637095720417)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [9171381261204932511828412091348095080017296630266249025068,334986226650931677965757549813882951213,334986145461866095072833575474259826223,334986226591489999765774803113902609985,233962301564951795799691970297423992390,25962722369331634455210688206870178,6214554059324762813534612875769295497253319313948062536839266350241462,1032592053138908912896578764484400299262313242698714332566739265879211853299904356534540035813480431982285,334986145461851585602031137876040488654,334986145461851585159093107324897466063,3735373236793222212769271627035681732929409514817110186407404046067320051309745874,40891863459698679882996652778886873,371667483073319901951898612553476608325549838197800713653153811741586233053086987980339232748176893727944129186571715037765342938,1032592053138908912896578764484400961856937293412425904432537922391442627829938184150797666931435724969888,1032592053138908912896578764484400299262313242698714332566739265879211853299864738825767575037847753824238,8458994099313941814448773906515351481035458563156921326840823617972893686584285403563457340819622940471564274,3179077174009660196687355942899,92603336008412469536880535195780082666301161815491135047571455]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 641618623877418386675835725739537488028177793561463902065221554545262283217250352410893441353022263048773401089737457042484853217360000669621845915243204486383095725978501033640749992593973592924367180609598826889654572604564773848901861553873144592554715190512034082011506236419154175093637241772793447927027336050318314187809464585670882188887217682572211443495848431526565829475812585017441231983536885606552613137357665352438336467056748665578960088820436663269301833045968667847153006245147618527265574009625442644958199810108227397435413600734403232422642764077215817240666806197341264422296756441065333189104470750822132697555553534797271565902040534350415627163829192201421627637177307429872372715909870998559001210127593026270827067432609445925625862744276911909699265520660755176535860705360702008991956069334738816141649201213150455871771673786028043898736526325553197339063669177874328169242483702172052648329023436081848812037342390880995605667089924159267916335423754729895092631401756428663583827225125793182248389905517721693676470576603730824681185853159681453123517412247128426348809186059976866845028645907116551922717080310260110257953524479828991513715406406886622442153325240611008832132029092961184584094060629608610495398413644493368129190592257340136942298240371089103257017365499641158780264439359816986870710539560408163400761050094953305614815693099026111079396559366216702135339505420561748508245310705049045639025880183504013387620380926238158673211868174585663021485970512363743612002419471890293168982571741098078614597829194229214585341732463938358753482676581661798350309010880533248338036684884649562658728145159833110881042732665657230578103245298084126557737611816180536442695203866879392799422772429937606300545844158127705499798884129547374289514743194461637332615337355325220321756000369495769911175446056130140167796364543415129479789449912456877298806962277381562036984544435196977343632628182419429316679177355799879208767399768088802612549545702264843043678728556267359809907610589914788714785366302470228092202223321108009469088813305100757209698318142769080703006968867545651059440359666952898449008286650038653566113198099690838073969860536487816883574399333442053294617803479931994737773627645800805909026677910662881107388622242549536686239156448432466648086304066510686198809898917029586617136399828680117322675626176082090935312417436280245784983121086897332989919104185684268133050539640979737667889705760745169745312118264212872735603668353770684079717060965633071580302721460199501248802393618291538357634797598712964879140589766480746174836653358893083223044559166770139667943886779876043465047630786913299667240519261885315201786421502457708958082512905929745060673577134401627052807683472958686615890593045237756262934273897251100448)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [354250944663802673377483312747415607351,1053716383477539874763052580695270873411886997142509626,68544546035092184877925946867464944994088848828024557850867004182247094307712037922023154419505113014651446663227,33103358707245695955364507380619328,284701216440290348463198665383811862591478921133990073511281006667,2204199759058853029722112511207627849114225857420044214864957944862313922100847893221848160334,81320617685381837570899202005878625284055472391988111332949383707447864614858510379414324480788845377564350912592,29856945013237477957422596354381906,314022468434725911438881826966627369193834849381849770154287382297749207329407278014807134679470519504805024455825491,2572472061417439805127999063555251525174869929214742314845566174711938711711242348886172891452130358647129668316314048596,2572472061417439805127999464077265192061524211316533569897500200651654274307627948964108043510581518114392838095906117717,2572472061417439805127999464052820760345510378281312221636587662719036653583636713956474358118328942517232797621705349206,2572472061417421457139071543505177776049962302274070906582316469431905478614571624405991180735862782720435094957544544345,2572472061417439805127999464073191120108855239143996678520681444329551337520296076462835762611872755514866164683539322970,1486465042300332288112805288506324789860444,314022468434746069961913997079743436155969904061036424788954922029698308927235943044620090495108351556395583202760798,16458734020262000240233576893060114972124747876,446097317110909466358945896,2572472061417274666507046687068450616388047404032720155272822803181608382792714889459479739980330620323586331649203345513,289791906470760073696248072816679327851,671146738650028855921831808245963268867224993924310177309854478451622372739387602348205880553834282218916620320413805,334986226650931677817625082695322966127,168821191800840131848027118312841203530778204543089,2357306247030429951114795391092,40288013329350044784757,4721249388425685613922102705367526409429439959508981761953104859774841546251830208964304649772545908082205450456145631350,10293792992105999044109284237912422781807540788349307123162104582560159541510853058518513547946481863306549381,18824324472458768444223765541558410,84326752191332344169343256476978567420425742796258862294568211717725961559609267826976657117221994593605615392910,303082807224773112025065313769204488335,4599946617810740662435588970399928033282851960889215529703331412782399057293031207173887090294473128303429836611697285264,4679299420635888449750258115068894045430353403355994361025383676468578889950244826435162841627867717915154577,18323802805700237779800113612640565333646097179008016399897632067059759518814076274138489125640339,1731607412549252257711808692671552341163628039615292446123796425410660758570339381048806774933,136924114612887213616314548533523421335,829419474954409802416448413734490844494884033455875334750361884829,122767958524508699323303928220171698707470600651171456104499522401398522100951676306342873864847530142,4115774765669445283954138384671264058342041605325097239457112626740429113173332383772935242745096288251117199349133121699,334985658654310536576153805993287620772,571203542558091852273659990765776883245997092754539845409663914734398473399823450497524581751791515375783,2297891166231496493352251136168,45600675622578395650220,42269215117471162128203851665414318,666178500078648016661749103677112400139715781966077582073260904176526513218200548009924026712052616223686116428519599,5199528304981397055158117111984,16458734020264515268927950014475726630477207734,9927211731502707832407245422353978278858047914271910712097655434856082204342965319807327670163229065915963576,1341088528805853139772584984166979449330350821752608953,8367254154674338974356194685969841918223736429202216534529663231001064772402831721529225750931944788241979580,37484250250169572950358640015120573,8367254154674338974356194685947609837090171719683703096052247379941846033595626913725457766096289639168514238,135574886596,82523071487762040083437914542605764303465983931454347302170825069426466327120954770418866810253772413782037403848,350923493178663382704348382329758357706,27098418441924980053435779555825870,316837683117942509971399815005276668558725851519719810942287313353188525616726673225287464966786452993278455298502451772242041039,301049833544228748419274960,5659320038822509001729186592378963513059723421773267225968639325515916572417033850327215994476676174790478293055316728017,47371563053654512605401,153116062330872989591869440864668469307376019335619271911456181708471905770503886364091389640884918491,350926332983410195683655685715863607517,370207522650437814187655836135850776798,1104537541719606767881145787784713431365877260693379302,114098477293,33103031856012343595293778450749684,5538277075787185161589065381191322331936237566979187839355846841911775576640934354770818742229530839282118573685224282363,14318200103127937041155648712332202118350412032,951961242420507963803127276428123338727776921780335631562807273956466689194212603528828616639232430610698,4599946617810740662435588970399931515699025770609715185708353306890217147602783518376282705659957629344953910671153076492,136926061714320151710385576345449568526,14767376979867085314798589668497680,68694852760389710204510873624748740166213199750725085235140483011207578288446434027282276583972974106225056192785,33103031852386599208192030580414739,5538277075787185161589065381191322331511271336111098416855707441251090259786805249449144620959598349366356754856287967508,40972993098104874074722926619269401,122688936218,388068877769407265973049628,8477342088241862402839442136319834081112209590906188964609469422203285572374510926647433007708880448493492512,2945645023641726980664005457143571125868833,14317862503137837377791632963214300420528773419,13631047040878708231298012071336236,14318200083851615291119681288137641986120325422,27259962848027163592706896432271080478090783479940418820129482670258180355179047065908,107070118712495735469067574332265460867419842099536808995035449,2341312180296284739086411122333524329666874,330042799611146500409760059,180786690877116401986188172019386980669,34401264547526950503678560564975934,10220401036394316735365884536232570136722749451487250343135371624728896415653617272091844972304291304581929280,5618934213783898297864075959996318940709924206359751253880366940229544525393210768721624334342820705488935725130834286914,127616029919377287749315835185279179075,2703769857682865580741826779461,426754503997075399563647302,1922026475204566645936130542418872405956942,2901987845311006421903693513874058344995151,5659439476153791822494298813219267073389070069732930824353851543780298192261153701246881843971261294691014488146412345683,7798466497908801239476711103875633377364247181831136435373050828424832661185727150434906985369144730631838037,4277165383049877088729419393078330063605865264432054972408822438120917179640543213420330089181935328480435840466769451353,8238818232178894969704494924634444410719958117916433815644046567820863218843671577234687503172425948882049371,16713943590071195630857140886215004,5457581767096969268162317806897017131519805072250798614139517135195654849979040879144328877102599486928095116594757802342,233962301564917944548577174166419577196,25111423198109535113332885581654124277511383157483258131880303,1426910071626897179157700441500650864271193783063672785504615722790969492623706386140445771817737074223890482352044879971208067794995981645355381,3268295909090913988742438033787,2416733410593332912086616512893,2248356640289046589891889731966,552514816676287322310941055,446118420186129790085994880,18824324472457735318339504377698689,1021393329428019894330590171626272680012220819664871820720321275385473730274584620236383763138114845448578,8367254154674338953984342406517893675992947492746819728902569581653168000667660676178725050905054763243051395,82523071487762040250340433159820960858991509515280721980731478461887286653122227444475447932999989413536370039172,169496772654139063991693975364025588101,1219691643706588112381437673259745670076806,134831243016389200937350735688317749388341068011911,2069082299643335183399969785582756052769160,314022468434759510344411725401221794058714925970081526369910573033779698554080773504124797456654960317949575434901898,676029001627746633730655317029315267720991723908095211632363957557904044959022291892471847373234421264420383624829325,1592550110132024382740481360176909799977499658362657167,172635677713470004038940425531084779639711520661430544950069402313597511275829433718178924768793851546344991211044937122422757777,24831626732745002254057569048741681844787774931125244418564717158084549998672536443282,14318200083846341834907335207573727594965735827,68694852760389710037624650302093965830106754783401613765705352817278412003974543317430522520941336355145777715604,63885037550868899753793217363434959623659662289287044162701501156974204327825658305801489700229606890752983996822,68694852760389710037624658756710490538710938997966168780886615767233693753952680939448136927915004381305135208855,44708510044150818733129296619431588571426292768803797136780721230462376908652656673115951248497109284353941215052211839080856,14604483842678171126063670352779675,314022468434725911438881822889570627122060127829286111755875039313120749122034264585392337019439667737873177313909149,204715715834671364975213941032007899550,20690355645787014686121191260035489,3288214172222870059355428231586,26936109643867417779956117622102436,8762912169371864912962428359252390,36835133924361464179372775253842343,142242973697445304107524609321104054699,8141604095638547892118309990171948469500227379693858658732,2297891165050778758643886168493,8032388858218151860399957738625455,36541956938209240966662420811063165305217582471600,1069699889406013868998261840307,343615579006593158382684746884321712564,233962301564951795799691959301502409141,128626952999588363535025632936630347485101756389815,26936278010966315509361283783072184,1583419743359142987388688670030970116413065863226300860,220660366912704817580584099726724831680,579284300198148244279009890291325492694439033891186931847733025218,22392612131991309025996220290668995,63885037550868899486750018604596898323870667864604864359725471190904694661868849418569579622323344791835981158856,1053711998972627876073664464152440909164230584576645577,2572472061417421457139071309881595722200422040318571794287553934761098345855674911448315325180580275462874936196066286027,8367254154674338974356194685947610741715868886213667652056315898442926371744513484471764632135555443155573196,140913745701641045126359063014675585486,38332820853849744993035307247382386682656837610007338459080513651125318838695124901509422685932491080326342810064,877157786054998457443349579475537218708819046928726010706394421715,233962301564917944991317063940373486037,15578673360393458889242213577300439,194757403643077101867310871854712102150582258801112,314022468434759511164630747194850840628414538247055508202146805629202629306940644561489132569932084747542015687301594,124306821948560363732665302066163374478229070247486360541017208659701819704591342979877134634921374460148174619601886513513743440966303455707,196734181541972067974628985725641660892,24015393153007870083274670648596958,180786691055414826935007835987099818464,26309973458911816350915357375796114938979361593826,4040897443360881755720910543332,311059148824475478297567515156626938341,271182714549587963953205421798855547366,68544546035092184877925946867464989464585594305542520250788716673652555004876111969864572726671013943683186203111,8367254154674338974356194685947610741716084580600161532731908970969315918375096337343628541137623696426965480,947457777722648457281717724586080583719404,3466384448673411112218627906029,81921844586571938777098213476977963395688841291687219756127339524855294327396172536944621028746113129179270126062,22342886072011691638093200436153179443117145192406532692738405813245987644891434424823,154869179304103502974443511299638335992,26936991098281375648866253807163898,3288206921176925731781333260796,138853762651571833061167019991593596244238330665471]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5911046982509249396970010391305113359292183677076734021560524867749492519366534606405003843710581660304442129971989455433544971061735798937815811538565503299529205463305771298571531773648549116477650132119548376943363911919240965828919845349220362153806990822250688153082483254289156883046626793061242118462636105029815412685340296901511979543769720954928858050072763303496777491123386806377866832723558034496259095655660783206693089708028714933499414128445561888361011683462199211747959079285305348181689684377885970346379482911541239170047963391463322673546689097313499999298769434777736190543239162772397802807325893738154478140805632888168543220915763883300560824835592887285607697514505072484374075906133001332489605899079092846533463969308467986463612191972773410576608737365003283889348166109646697692173740806177590372611119493124849919189777784729853368157994923329130448390044719851203293853731082237939364652263779555965542882045733819063049498838023824106202457220215075076247267517683157642230009206539272883715010245006022674908892762552655745458503834619151674339717803826523855139666085636695367482538326071126323970026473880338557293304290083943556275849950829265009592615578191522528928113357568579373748444332445642476648200728479532946233612304893583565169173070447068244055094440520292417528886727699089773213449041158192184076080578507596940635879688222741490178170274902271765507688770884573745412449768657360690061802574240170221933908575307917626350528190346443327232579692501988794802664846634284347207719941486785229596936601261000064441399940951607132499616959732394971090589515804947831473398313815071184039888258986516953327643989703174537843275835545179820431976337768176704146608426220193221412264960646630756349058428445872172806619515935061168997303852721244966677170477981462697217639513639183893711675267721624455701608961784009612330987634519745884319551241899555715032979469115455855178183318673709958089210368390804031183249604154831858424727040879988648027382000922207093972692228568957733952914733364915063294876130515314590593403533718452898220235387584200616037551598183205056862338780815061414367166025427378279166158028546831733790940680604464820418590661350075072371081082421674421510344303564535958543976747160409954212658467314151362555256780233266206979863335359522287248445387039031881564820908710400291189593089807985532590566655347621812866283191171769406792833438778245493761014940906755930286291269475724317823472399981113214893779370909007377356579623578318457122828244476408804512346766742878861715179505063207430953822683674325269748210192316445166481221636839720051221276153671157901343826552658783911730387643780145807181609937152892278197689205681532423733656064613267978476246974036532436735943123425877820422940660122532826247835650859942822927301513458245664219204091829978072769828869731336545527865227630944634990414325134771444215217936261305293945046941042922279060700624885515105042100065112022990869758098270263155348011943116229010611052789534250880505350609104072521973964916164187035383996993364059060332118017354023425864640974159511678973988556907574814176529675463477632754134145437079010917043670543544147469097586562847387615243221629453817772547031672324913733144296188631914767323079456903731219491479013129509726526562881843653055614656713358379148130618577094385979618125174846623724250041512158383208855493946861847929055702613383477776596006969020935173525546359204871162947969810675342609884507863831085745479310293202204998927399477870952243077942721664915636168777267721085251427582577906278129008000689577923975462966777173477670424404664030402810356973174915888056942232623864626708495159794794335758252514781)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [25962722369331634527283676212894214,353584626953448140462850116347560532491,334986226650931676194563805780498979357,233962301535226727747097546726480321098,4679299420635788313114843459891951668817809679281677593718045263537717434082146286281889962604187646102182591,546329209269126762632302446688593689638892361587204096438724303555,7185372117009398029274453119819309335642628121213823821926423788100293,777481973821236552469763548754077389968708364873683813559719205133392933643202163692959056312113251186184357801837465042305364577454391900084936,36348613611995264138558119378983628,21073691127131666883608571609887875264790494798792233715141420557891144484574385263710371065267356475015005065102356826397389,10073617124970952174920573479168457612478216807719523402843888776783252989602341951058895376633230651067767502,107068917050398891174205446395851270747823985072817909027412687,676029001627746632363523444821889853142365719488390144072600200050638835045204921494707322970067787876675957027281617,278644593320595867425281739901218278747926050733860478624069801983688388483795,2221504870350406302625161279719902338652885,27423036036831769076487460338375383,291097237868849395057949323310351831807856951997353089362883161338110290350569352034668959759888765388727714666574628954466458330,10055269136043031586529906889002226884702888261239536169328868086078670227335000081123674617639990914189925084,3763492480381030438511077399263,18290428008263973559782594599436504640466005477541859548945158103172426715389818025863223313996512,34401264523347696187571032771697377,334986226650931677818183599426451020514,233962301564951795799691952692352555747,447606166437974528901801482594923707482724822594568421091072645863,38332820853852479290089321948391280394131616681039782907756114497862304938169859695908718701239944499062911834856,38179331366969968983800868510467079791926996321611554942907506629709594204481255429484346762188945858706984645977481008257771,1119553376611930238258924976790311678721527968246209260,36348613611995264102502930590767854,289791906777793382988576456890967005935,233962301564937288689856581540302854896,121319354978374359577964099074269142554329829448434,225985959915705230259541442760958155507,332934946894819909901423313547791299771391811939970482047349996480492604594936,482195534931138992587765887613063010206045028457492246853446149700952472525566,180786691055414826935007816193742936832,34401432941222658986463332766325505,5486522377953713192277177360387315661870832386,334986145461851585454241032296264899331,180786691213895330479928768571161877253,334986145461851585454096897308658244358,334985658634516796935760783291291802375,297767842768886324823052404841415875336,36348613544294089822331009730648842,26936258217225494326579274665302796,343615579333458902830439810956124035853,2814902813746090523622507485805807757531921,30830530399281401442425111318010643,197400743205853740033907708987118754586,28559851380100857624096555494546203,314022468434725911438648199310003818789370760325456452692557450902818376923528428695089146730391186124476341683329837,365738202831140108566825922545851415805729549682917254352053814204586607332380651183277637880620556307506903939914610,252563705030939839641123597313348868979,365738202831140108566825922545851415805725026333454197438707941377947478224608885886166672350630288345998022427122648,2314078288610383233451264711432899564837850,2996127357592699769379437957495615793169909598347359286410017854845958555744388227581530707712517681599359181350531865597,41945271052625512459063228756335615]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1007099758261448576653900710787308656136837511839899425771567868020297867475251854409300133980297918091193378150362711949886956725763690012089461128170743229269704510686550921114214599177835201656222829209672084952077247691931788183427497964977715564502436550587786632359297363747380477790949473339626696962300249475996721032025944327487890404318628583985152612504491619977931368857191388260105152750519028682460324451856190650992292693113256156901600932117688167211789616228199789189482757553505579091319346480658241936305818308095720139809682333579449730708017111083233433151065074091025322595813940602528008071259131339805949769261916645290972548708300161844304850423176065865455650462440473008766014186021301077275986753168740546846616085053356125651996957608474063080468294343195536285979911830465020365462830003127106880285927361976092275905036590870173414393842688568161461077687864518382369227671237620100562444079684656492317915608702387098428944558130144728045221100120608865757483345441205184441984001823437992581456621343853014794517686221749832567315573418390820652404287809613591664841594586178658877379752434583773484935731796912413748238067150915828528699182399884612573002026109240979207094425799120454081802299619097067922619085767178566382119458935782952641158535183507436981728709128280138704993957721774785113317437077720404531749909582876297300818266266947327047392381294453857487995605254482917589738465640512630508768382312919770437393438027856490942075837080351009823866953060037651182922946547060753637001555981535760810413586714279323741757968697715681456802523916904874851766464181607393501203892393828410430809057874239512766421902782314683082682847755543466007393474278289073298844009430739910454487494441317381569238918952588837016334651056244166768653502500457026283310246093505989186230675582719194392260146880489323906058337736430263535535505497098045282747047183505256096774462695435051898547545242928592944517021930436410440720606746767064931053936620196511189518561596490674372430477559370871341874123310481278609842412624890457141874441256393185118964706468362665985619797998692105995695727833740600661832637331872007037617229352580529462710949077441131749628136384542914034205003786807642380955528064144062497781811269918770851922896861995402319340977912519333022869879521408529989066392124010045031144571362068724334424433338966471211953551632018107186886355406744352182253055439837800268395499324107224749807020342218307243295438851860643845223297991916733331386083541705240820608736429826499239246373664076658125652064167206716876260702789649787984246839189386719914363555808791878495842937011165083168088813714034873601083963062573474214708529289393995401927356788299011581903598878525988176427509509657627628982841564356476715463919855092195098090348810667180231237622698563021209914807940490090259031280611514718451757878006274898829780028923353418666981487675252638561028446843734288995327643551397846073927709918047635572)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1393297141348765720095715604861700099507535719931853626151082981629293544024428184166324492750614056989015598991266661644623373895744278203833351,11107034378591728606936492443453446292455038011,30830530399283615249898735058951235,29856974723799896870402433857526852,233962301564917945138836955728106527827,128626952999588363940782770988299100594499393821780,314022468434737110982945257344398691311935482878804256882077154251470464198678728819502254713475915279047960916696150,671146738650028855922165531758982837091682430837639329157117991328181920911870062337086990224280450782023906541214808,180786690887019920381739585985157635161,3268310416200443119517873314907,206045106198705684326987529014492208220,204715715834672573900997509266607873118,28559851261621995051022207056125024,353595011656118440685056017081438379105,289791906470745565996116862691509181540,233962301564954213651331188545892686949,5278725039999900685954051054694,314022468434725911437613442048154182564158507330194729437981383055860041776052469754217046443325522303931393639554151,314022468434725911437613442048154182564158507330194729437981383055860041731478203940838316075879434252483076760378472,314022468434725911437613442048154182564158507330194729437981481141570102998347510327281626544759711293097056961404009,314022468434725911437613442048154182564158507330194729437981505661498756852563794890421912151714645432844987853282411,314022468434725911437613442048154182564158507330194729437981383055860041731450979357155800160254085884737661633141868,2572472061417274666496929317258479063565586492048955223555943489993605461864046433785514755763317377961611063404139748461,314022468434725911437613442048154182564158507330194729437981383055860041642247998563033307583230585143604382678490222,38332820853848377861036797125018821113788880289330411308347336798811040250424585441977052876958334240564965383279,314022468434725911437613442048154182564158507330194729437981383055860041731450979357155780342332829668113430047988849,314022468434725911437613442048154182564158507330194729437981383055860041731478203940676017181342186298078814453996658,314022468434725911437613442048154182564158507330194729437981505661498756852640022793153616150105702783563723769486451,314022468434725911437613442048154182564158507330194729437981481141570102998347505674740212762183121526737941207030900,360820133009094493633231702646789152830513378008983840276998405559478513226425359960940907214336650457480327306842010903566720117,314022468434725911437613442048154182564158507330194729437981505661498756852552905854680442110003189920970329345334390,100625282621472132080333182549726773018324115131784218070764227833660186733730961772385677785287466110,200727545039799747142255444528862895231,14318200099804866259329524569989793177101507712,993848156205877428237341806108847068824440280237317253,676029001627746632363523444821889853142365719488390144072600200044651427944849711552037369774388790560356319994616966,29856945013239396743133605307784327,252563623901301425181817647341434739851,69446386386877337037684292034399555137665388402239831490118245123769829907217882934058615255078887582244211825804,38332820853853299509111115577862920082467669266499134952966951547969091629162901868525582821193827678027348745360,25962752060549764136460023461878929,8141586158628819130934744450660123121291832237798641998996,25962722369331634437196289697389717,25962603507745049890827035566972054,2003666992550641086477705107862196843879577,25962603507745050016927824059604122,233962301555014424824553915727936789659,8367254154674338974356194685947610741716084580600161532731908970969315918375096337343628541137623696426966172,980516218044207988565208046749,26936278030309866492907713909136543,158194359307965938592297879484937706657,877076629774086410166747934271788569830662515753605264844727098537,2009122805207763683062515743160093160610988,16458734042196615108465706742883199477696535727,20027555616769598372562069882227368344085372085,194765120027594840750583867533159687861340559482040,3722385135804642810220164857462014488665616648952578148770505569521723721464488593780010726234930616031788762406706060474,3722385135804642810220164857462020953989173489947231587579864403323193967320534885575400884033538357499573867756277308628,40891863459698679865002054337174741,4446988934242293590981405940954,43243166972457653642323422655716571,5492966921182460751002007790080785415830957153774750244060,1782773906576925186282236255453,1069691426925276478632840240350,149835186243698471583871639726984313239941583671106514261079892738095917688180258063441949455993576671,8385602143602259526077227819990893346085947330900554656768983076632591273221112078287300638130102748058262752,28559851265248772581945684221500641,28559851261624356414445013590613218,40891804031323239249034695851908323,8385602143602259526077228852137500195586398863749059793355824818184210703889848787278641536213312410567089380,4679299420636288975840981683153232469986769614384738952836457394207457914305113420166406052672158681574972645,36175377190621843296873086366920133368953507519719,128626952999588363778523494159233509417262179032296,10985832063025210152712110147159434193098180761986515016937,522114914923080699307790453256632087842520991293457984160782429185863234480030276481104923629869182025516315021188330,107074924672382841248675162690233555042119705486791691966160107,66690577303360200516638482261790904947753847081882024176360684,35534330794537279670159829505658182593732477362387407327343826615194199085064092722282962061366074043815893578417288379931886,669741501215052879916647627000404743658735,951961242420507959824055710494366280220741603096712481854621214061796880558114632062847763448864310861040,22478475410929869639031617402431473833229324807277610410901614983824175899853645722262177362972052745230557577400626953952497,34014232583082358616608751840467900200392389016911309017167114818950372594,58860034121219976178660390804387769077418766791119192146662494160291994867,22068856289640741796490969813884150,233962301564951795799655930492403621125,67492398958009507424945234743839548495617952351819909848776827612297208549210447309348916884460250854706712255825,67492398958009507424945234743839548495617952351819909848776827612297208549210447309348916885198156646452113284588,13712088541468637302259440001440126644248170334917403840537353495500469493349140976877371623591561913255778796362699705736275724131299611496581012991]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4887230129796713287333321436865361231396565874459692983250487716320486530950995116484273402036751479426852928776284345649945302693541880205723395521905201853777588562641060606765393595208806714008305564052635000614886173294099313104209166893113544948676601795034955440002274819057866798985378313223104911314596046543456503377933340576773299777076308755012096830150180219047758892533637503423965869407400868516564272762394514651766745463890717549326077180365463707278402901906716382368895496462520365262778237617658011693674425824525369835338408996159540444432569875811285856276875656649589629861052926584902922423866719600382095161414488093516488721938665868027137902158966585504949128752726386451495104673872529708439036403711745378943256431889397541128848585328812763048731317875821797472714155091461678653916115273170935080574136407317164183702776715388287330523409028445661237156122644254714320003934272256101300530095078876175097202280197356766905795280657478103358800100550323663776236651656507833164541371904593335289251265292620727218600237042345362446631601339840568484624355329765959108366310370704370969905291380050866402297823185860473776337683398376103963178639343224349478594320907352230175800551311891628427468448663985962806650541187538215647127450337992158759872261346229734466262517038170545034678216667266989931690897391380699439123310467214671404853994159774831359687346180758061779473140307444204995607205877260836920241883341430097516830333952882082660972480092343947910442609784685442032718455662195519461797124257538019737968329712163467897876568154702126801362313636676812196710096029703039670076241291165321642349000622081569493941331786607012082797126729650393383662486568665022116028847312767876422979318362854469411635951671928608402935238647189520782804386006706344157824762816894360385840388125296944661561823946237239211454520924307157830530800630805202190527207952492645823177281037421839628519007567800035608754205799853720046170283179083998502885972780113841715347711419450815253190619093301916966570706678788224942707955129163452682695328458489251510385395366558434552105818586172920615794887941509277739803791326251979071701587162510587941330604535480991976837335492551104741241257420570434967266855605481396209371185355902139233415563807481779743243888729748907375210863789020095112937051523025269837097490820213213035553688837187405610359368364871849378601053241018568575626792241342911735492689057850135876690687551677793299464102353058712261163378740094726685429845605962672027304536179411152885645784680312211010175473813103115860687870710502481925344062826754582418842710750236434137383556033751351561939070357763732185048115882690836720987445135592545094891675103607202657552536685001776610021303658020762499200411325168042383644436302513557148560222757871617360803172086760666014798315139527878567854178904166536519757135619122125706162622703918911446834478848207798339671769938121463204219043758446013686367825182004790440894961921349890939374261124570029285745254168526633905829223345072848332228150127965733096543941810107530818823432461092810297878522944317838049408910673968635260245377819180864930009007079486367580875130337)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [84176445466034819243292569581814682197364671667957527229106064493099410447711832651157073376470693809775366938167,16458864731231467469327042320805118295102561852,281816538684193284142797183596667248202,14317862503139297711283094850467156494349606632,122767958524508699019761896620798213858014342862780583270012133382281048687219580991122854199601242096,3238213283663347449659680012711449762228796812797098740114756940317477859705261619177381425458128807718916863240190402559]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1350491950659483145778343904954841375234610836478696215433978209435762293221630552109622783139528490154848353681248664799819336977788444625545505823571343604130684477455567077728983345954204961706092869207351563633843485787201021566615244388470759219292729993286921829977282252566889756538016425847217813394340436654354773694148360707702499187981945154955294907276485400567071164648417647574460794592945661500677529018980438722094798328194483011598612701334382011631388750874751594956125333959748785842168184026799531064221859150981694371173463115206595669261591876406292491513206749677558321329211810808558287906280899372545098146997114018131290585735547910254654247270657067890007897921726854090822058203088840990553221001532403793761637786922103192328061951091828043790833269731869184708347362397703446210482770021476207592217446474241689695612627726294702649863791931838226767636354677047242000166957548635576662254521771588143339555296917063538236989650240873077035375940608504633580033162289557978130765952031276053276413019741131129898388187237466974394710941787762406331098209182138273433859883267046450678130218023917082364167331227846232085434377745915552990715012947765816801675935022565400422256206231540919228824867787769698938082556440042847690016937068788123392095582565239871047719809394615755597623794374841833480790265058390091731101933900874632110748063218400385705319024641957210856565511342566822610386462453327694358704436338734992026442216482943451520017852875864706629776222744285657091011573209946436837931250037153999464673252240389305837723489412847950227712078058093404077825989681169261475148852466351163536961479595042464262601464473360349437147859994112902375393965507127590321506596942298874247267670628021742241243590607879455467801544143427313463744343000085472239241390871655705307172453685140953066229187946488768302724345676493316759684886017711874074146772154633384273655333560058326377951442091345957197088284742158753569999861954589121453225787359170297725509498285216330598084932872209483535586169585939716136635635274850997377770290559588325045208399072677605813263560092466936441694441952370680962546431111607647564432974154312111036039770113747561575230801946825742438349376207204500287317582425422777157135629373954683283688575228299960146791936886172792380031024520200766161938544214741480859379748678674024014033023033155052326572363992926753412709921001626504005647116281705278682395668804887159820008210743158263063386469979611644176937632233159976522527399291369271281596006803216743692255656908939169292898300256988731250033880760743118985419640169859924780603091302501080403863076609266612746631047156832365175700271455368826731860272033929413901979790481472063213033732512987577226607416959701842339512175402079173596602830985729273892025)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [14318200083850317216905048909522183458692112392,48253138119926265622074604223839190039467764091448467077534749212419275825272981004221834420636024960933307719691,30830530399283614961624373072928780,14317862492503851152235478095038229447935369233,951961242420507963803309460928650907390449809250597685137325487027598005079346867305039348581953075454015,697758416799373967947318251219195395188793061036131409813955977283,14318200103794903957036598750701110881824579799,48253138119926265622074604223839190039467764091448467077534749214246242211035002840829639195309475626367513108703,68696063736618479311032973149883973613849284782132133407546402117672251414729254415032544499303196887211239907570,26043852007751997259647813480391111,3238213283663347449659680379879049781556245633033267167038702130373550406387889102632385448410553501464404139577736012241,48253138119926265622074620637206026949948399185781247228221516005753161857068745061296898477848590410876991939067,24215299532456151647895537393336480149878332007865514671166265497172201905096325795672150783130702216519726528046159503564657170829124095]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 334361979682599913266754505063571853735277359082513700568381398306774044197681012756288614769437960361830986060310936406976793478575882531669622220762170782432570159167305951507738268533470365402272728119057704102325735093584436925252823211851973384022207005298207530082063207815584346867169349224607749472851951804902854626826458501842277337309809865790317621846846179239849520628547814399107431853958464251024692622753485872988152632660919713190889946126214421057279655997604147269103482452432863247204320637236475402793525183043442908204596439229207147530608095752956546130752269537567529739885223615424305861348835048125316032543683940960979657918452260545544375632283754967265883249257596435460319351502763384018422936291720920462277349914058106593497054360369038354140926679571860871418871130456027692569846847342687344278233077456871702271594268933347591034414687349647597225588850632690086317091431512299980978841507969974619066594442720697133220563065514317238342629506567622417708457666776017188555759541915609895362510196334772910604292571844917281835293855682286233309273439503775123260345770775991429192107570100855938116690754540539059236848890265702053568600443567485436694388020426033538537990355597006403757060230048361185447151875414969540163631468818668531969582494242789474662893867751515208453400726901930729808987061362498813947576095563955802736307916348856655605804654790245590416764962849401199165232315987754964584540138017953302421103693304220176280158938841159225730339832666666389401145798725453452844168444626241802595249821546937929861645223345334127294335915113239852703681076507469272687470739958609783492493442074427329540388535987948249038163478761870223806597616607821704889869994246630612887425646543069545990801114209042741915309070447417164539776636590651176654908684378561586367878591656226257692546856794722991603847906069080560056329081413295945151458892082086211541857421063816771512662548126359656886479318862239783966032900470124432860222447163481229676442292355887980757164566610863225220076656969412525574733386308553205014560153368142545091747121738952723836710203056695783973479835217361773793705695497829079516010031387225332636983442425633140644510158337787203628790199838637253679922741004078686724275583878546653957541891004153046169092098256642020140026814749304826739616685531053745503106093612244520629232464737871654180368311277453178506207453541670448956119861210928438955511328822493133943676903623097792825593792687494853030610802060007261410250707673211107484865290961126822278832969948606325357522923197263971272505285335381269390657274881768398482269951429397751950044277407232881513829698492444039491425162722832871451366003471128893908358867849641606860824013161293611844180305006811267656462449613473506778099287526033408538070930827899194995277272414964902)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [64483881920966110857651143415303305608201849881942468474282591,5890275649405061721444655839502688836663622947483062405788759278046040265755462003972248132622695128497234549,5890275649405061721444653835917869877864717296319392953800628565969149881014768188991923146960204231713333880,35038538817944593110864683612884471736215052019453054754816102353487395511071438898203148541124889260766261312927147181056764,1780226579303276597539201653060058074253385372966463827163157690827889028967286424548360249267534804844207473451678065787884401697548,5890275649405061721444654989444237164327740187655987865107360483321329651935375061368739021863267390634173273,26936278010966315509361283783238490,93181836479570497475268013209216162269107357229916,621851243107704224813771636891617738030615056859537519787515796038245743153056262093460110326922647468592748523201374,5890275649405061790707858349437797221668525977890357117594186779372293753122302121003794299271875397430059875,4610114798636061347970925494631215201031400168941374970878533577961500322807028111438057816331624480727402667618831803242,48253138119926265622074604223839286380296254959579589648904141395864226493125813626910594683745315269030155756396,26043852007751997259647813480391534,29208918073456638319475421128958889,48253138119926265622074613673527242736788959998098328448467209136495916414955455933195399719369086498977553163200,48253138119926265622074613673527242736788959998098328448467209136495916414955455527309519529358932884963245269985,213351235647503152921245890713022407654,26043852007752882703433721089270760,36107284668736739320951000999818657184044722015962668345517884946348436890756206774019871368432728225725718292559387223442173623903338409552565369238600240221758463]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 37336395134692634558033471561494965906239156620388251601937346852384790414873674238423809643202678786209882600091523974427861851631062229255319178833715752517204726468347616263619331009099074749161614502389043149615222623710162566467541441342292506424917735294459570947204153120372379716658974168988130663196334884276342337805162676726128393558697699259401847493140018277290191807245254808326337291824611196979260905159117399327764151766753053264246750473975948526468340917004206770775266254241024878319291515632877241885295274679044097299528125808085937529089033211783108392788823474438165012426740109667657747178262840718757284373299625635115227694258494299851722460787604882919111653956751273281992651134368271378280201332130846794674663201145639749509818388949868757106227304328143494139385554041510085502949659489191041099204089927369363495338029702038540120074826469221857147516779140813673018969839144626590241195000538613911681981903839994179224156501355773384246754283849350903053099781910158026884928797607101612065803896740915791819644116207964561874622072920309981531805593692778828015868890383973694711060678459231145830396122270294585009771381124791828980149937886048623718008395492832541039228000639034474785367216774189388709605120121961650907353938700845236958343459129633048960473307555723870448320337438925902841624448976616628666167593620060563871907805249276619656510371817328751761364561161379023138339598709239684454706856984252401719678412384124355983611713992349729268306588916659543624134321404023162425710842067661293311614682157414242787706392086706113640223346579245120967536882866484106589339758942908627290394029834968257396756860233144679859519164281185499328809167332237012286365420989097729683610012800232108898881750164618932227331038665773188722825278260933612604483857557969022693534370654381690311624307065424088586655792128678823614549166349266802725144802034845438991677119360934754336805178163147891578569087618064437691965841696942257132244676026248640563615631372252868162906932085960358617954049006010875872491351928353667475999292205446413868834005444454767238193360751502841194583688536243849457107452242612898269875665784862022919798167177086875171241408184192486582652814340499171570869285081399948789604692931490972152011406626159273035672691767644833759445469840698100949682436597107127136631338960463164329632193971401336327015467639648369542154345232527438172343271934156013008201269996810417845734261418859486350467863914957150755710952676276792821277462744051010430369277678580780646475526235970935774093972451225558856847699876810387675813196164951780653138381035919782564089080373584347721410425573118850762547345527946185799866288453338715998252750832456769370892526934575479784505276724897597712584460476704331504826802463582542566021663429234481)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [252573197228347327122024266126348166512,28559851261624356414445013590386035,8632002709272927259836944890077361244167900002815660107125,87771946927980508229801860986916272012363631968489184287199803679721800700029566219546643367232382327,315254382392009682076093402421521664398031908405921509379523483948354204198334119418146396974439998424707960481621368,2582563900555343315567357152637107464163106549291385272014238243757245443527632389392644401114817589009770352870105916793,314022468434725911437980609648173995791378489634405835197387285219418008974807949667336301356572530806313178823239034,314022468434725911437980625945456513655900328831503809708999346586887929281715649589301859363072337624297248001205627,2384669249873474457296473917217047735707994450244029109471161079924875699285080358662939205730148866147296063581648600085621406541180,315254382392009682076093402421521542973815451580517814343886949828471357113189064793785014630174768310087183086232957,38332820853848377861081617388693070254654302881054530927233919961845252879954333262432146049109999116828901746046,38332820853848377861081619377986015893801865354057461355702670968514023961010355983980046157411930570450630976895,315254382392009682076093402420527017925214145808568318081220603351223271998920925436606535865907199429238055923459456,315254382392009682076093402420029694688805263792110102365850529159443196222403681390921272205920598194600584369251713,4679299420635788313120314501218980594750782760027014084999149400072694823207395472306540835476419863793214850,315254382392009682076093402417542896314845107203095257999711278564367300845710250686112801647527507988272745531155843,35038548909783731087778278227854043976786443972135211055396642987504501276328682833941882017802638258765387882434719842936196,315254382392009682076093402421521907231646151934710114043029344619607894975650606060682820613151294048673835146913157,4679299420635788313120314501174514621796695767786372065672743263354857647642448428870135603218826059818575238,38332820853848377861081616393985874207193039371684656124931330401526673732565794798671608448182861819721608701319,315254382392009682076093402421521907231643437615906848250103022278822378667080666088546245443526879731147099359782280,38483200975587119394054370412419141051764955533728166613691082888601139785112036895445487751560703719054864655753,315254382392009682076093402418537603518303261846509039735675062397615364138169696525524327619475165854275130378790282,204451309927573929042749872663685894888786355026070378386063417042890024345168832932015692951390259973499775353161091547712824715,233962301564917945138746848550918661518,1131140821794732306615783680267139384406278882437828278262089665957829318364877624033718341432391244490131,42270492671591704640658542677894548,233962301564937288689874595938543904149,38332820853848377861081616393621623789900715170887257017401920606531222450243518638436893621356817266245632107926,334986226591489999765774822905111913879,1220730611481844466583404145791798284653007533811230957724475824450271790844589063683306731944514240947610,233962301564951795799655928293380367771,621851243107704228094647724066134471003720989800339745532938439215023206186032475835242606908394875698287366493480349,402582038136814802204468640,1922010520655514317940745961476522332235173,4277165383049877088728599073838436491115705461591385004395753714971054290302832126543835087462218273666842474592516285869,10544383546381223011677062181023959285897740296473769420234,777481973821236552469432990505246967310283332526860266298449552677165453268287903195870477503835497760681124691384967905205528391265920206611920,314022468434725911438848472542037788042721633333091997402935370929602764919294702335091921520223013818435207698687447,233962301555048275485372888293210629592,69726994941171829597873142347487048234668473540896977844290334903800685998713518669757048257446520311,1604378042972228042581206238733214829042679740347590137,343794429332122643041855911793119877456859700312626384028127321548146258060799]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 79193793036159194389008417736676296054659293342396367629066399693223308753775434709210718787560944909020424875772190012274699833774310373432985566595840971770197101101108910117662926947101097477729855714765587972581345228527101179468509383663939983062975069972030160315517165729646726846486472422702621828451621125185388445761112967890464097532784669200170067396176527154761649630171674742229480383386998193258955998449359252524126980402640019456748540304609116866440372671990109778921196298294500927986873350360187865488205579340755350027011583525030783457537372550273218715479539578845624361879184809892693727311982235837235548396273929437854609945282764069551345488510616498875115675832178015362194382668870989123893788208372952501868464539252827369033679647055252393086819741502910326680894608453861690386173208640878261984086687089266328957659275871707737944928492981350045813761351724515092451523917441625749739476092566116689288239230643561462393270391088129939988805406671523388625250460111117252796987048492407516553024767548370492950006403835914562897566664064345336726570838130141113725075646403373046062411618736861162241662811107781489439651656208192423422556246527044041152951782109113322706022743975391184642528288941800495665751150379861066151154067911372613568659145809480717642027739864635589102395086816181725521752456243623525988234396441379785140951995069531764496866795106044292750515175969623139542201519727611674764053893146590135683178676810430452141220389248490117752413562430938126044169500241589939843457826453867560107961379559152390354689100571839179822553841348735231992873281577927299712135251922999777598958028977959520346117495259691916665221954450323365157938398166178580278022705756339812167945054315193756948184996999923649664819094640961051391780117554840375244432261978474886288216028459429489422391699876118756589215614691218464890967818915668931441300566694907547804172050405887974599873987136824679085962273883063476401159932356657212236164916403525666715340975422692321868822870904743186259707776035413149546341422971930452572151599845931262606874008137133138712331329948399656186806274338210797098400966431294619985452317660844648806232554064188554787044954807474954385580034100619060481079769461572803948105405633530569882042220613870373734342581442421144182310896017950100477687607173357088345970959084708133044573471100356578048298436979705499377496809636346656980758663203343119036452398906299528055321020002802063488561578707008074018914692194200001758952210888223033020026379718484795025637539532893111091172455299305049883103380796965924834888234770495778414529243919322262409015400736197870785066832404142096365504433420466132323994839000641339628933397680790769835337326674096284611870447378822137236982211168861637618510060128952453385117681313843330335268355430573318586635021518938035328661728714045074937968519686571600626056449206676434505021275934380013071729359656602513738191456698929048)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [314022468434725911437613442048154182564158507661505518968515681529864332901004857498457412413571420838571510398559746,5215248346573636838614993128776255728512477810431972992125730711232347110832122724795991223316925204053746517685181720067,5255596000918744785328366865838802789048879463444929609513709763678294729926135868462079431961927357669932504747255899652,5406899704712899585503518379823354266060385662243516924718631210350598301528685157209910214380685433730629956230034073093,5366552050367791638790144642760807205523984009230560307330652157904650682434672013543822005735683280114443969167959893510,5336291309608960678755114339963896910121682769470842844289667868570189968114162155794255849251931664902304478871404258823,5295943655263852732041740602901349849585281116457886226901688816124242349020149012128167640606929511286118491809330079240,661253249304098702658918678477660037987608163512787607307815646026797329518149873215094511166116138986963814301410825,651402747755000082855848918452624134536338228695171245640828572675735899075275570562240944602394910076762157303834122,646477496980450772954314038440106182810703261286363064807335036000205183853838419235814161320534295621661328805045771,656327998529549392757383798465142086261973196103979426474322109351266614296712721888667727884255524531862985802622476,636626995431352153151244278415070279359433326468746703140347962649143753410964116582960594756813066711459671807469069,641552246205901463052779158427588231085068293877554883973841499324674468632401267909387378038673681166560500306257422,314022468434725911437613442048154182564158507551077577419866660939888802494975989233188978804454635961384427659044367,38332820853848377861036797125018821113788880289330411308347336798811040304871093377342803825369217247667007104528,2572472061417274666496929317258479063565586492048955223555944092669012675488337910018792445776629102687838047000902870545,656327998529549392757383798465142086261973196103979426474322109351266614296712721889235704688680451361622742439929362,5366552050367791638790144642760807205523984009230560307330652157904665647480642850928202852581677056943949672160818210323,655096685835912065282000078462012598330564454251804344504227763912594388220976938913447868500265388760870787028723220,314022468434725911437613442048154182564158507661505518968515681529864332901004852845591489982066972775791162103539221,38332820853848377861036797125018821113788880316293649587386067008167509656319878776318572047394521821911999161878,21073691127130314067942844966981460488729284542865041191370289070028057374150535740107400315793310614946183054450305114678807,651402747755000082855848918452624134536338228695171245640828572675735899075275570562808921406819836906521913941141016,4679299420635788313114843399050149061741806675943653724163493261573613318465790770424911318917877271554532890,1414231471828594957062863142662243322459507089701876895120032623143226707877287859443366532388718077290729498468910787709606540977691,939058338617239503355530659304439230399240165201772807913252923157100778407550575922331804963907763940063710139675573479144156360366382838294044,21073691127130314067942844966981460488729284542865041191370289070027615922637084474296782685079992987004931154333450161464861,172635677713451532844587785969512124323670298975150417439705448506528168653623002389495379687851176830720157950209204560781747742,44045426392711730179837854327000629007631027588987285190063281928647279446581472837435457691590494584113287228053779323659807,79967857157704109531494150202882397257148981231906418611566006493086486679913273902066250751316717194305649878560,2955838529610502091843434108082496739987565592649595619549170938343247981958108880093350134784910021440250311385277987708403347203617,636626995431352153151244278415070279359433326468746703140347962658124316801460222332518744594230076592464891513775650,9191500956760398425101470072407618031476869535950955519606805714747469313106295553358255518379950049283628799790284252541180440642441327498206750243,4679299420635788313114843399050149061741806675943653724163493261573613318465709640786496712236181482549388837,4679299420635788313114843399050149061741806675943653724163493261573613318465547381509666760966998159138072102,6110451516540108586559292641866870224181187535279547941679437094550294477117883496981271612486678022390392359,172635677713451532844587785969512124323670298975150417439816024737657117022075281586857822620654767485381591571689765765042513448,134473851578719253198229512413651670271303238034985,16458864731228789904056062260281318852161283626,5366552050367791638790144642760807205523984009230560307330652157904665648211438281989704411468370294852565245917199967787,4679299420635788313119817177923267163696471021347139095991609172173804971749364395612225044484707760092587567,4679299420635788313121309754783237871047492167662206773579358347974461911557508128498361314003908620454045233,224760354073094165558123775058687536342216312582808037882272371080968981096222441350938979331182303538783619940161533137513457219,22149352037469993207145076353443399,40891863459698679828946869039146569,194391894559936296615248926689801812174572970157642,9266345928641498388631514995254714393483759466064692147733034915970381475124711760925076204236299394399905357,8367254154674338974356194685969841918223736429202216534529662500250246106951372619686809392790434960275711566,611520041609481721311779615737532774975443889218600220005541314898018981517994481092244108890322803730253,26936159154215434277492537510373198,38332820853848377861036797125018821113788880289330411308347336798811040304875746648893615525190678390738155317071,204720989895073403480123434609926612920,611520041609481721311779615737532774975443889218600220005541314898018981923880361282254136401347179816889,22150698958553257107756311260997594,611520041609481721311779615737532774975443889218600220005541314898018982572917468599107589967659220969465,611520041609481721311779615737532774975443889218600220005541314898018981518162844567020746627007803140091,832358321037008488630816514730607860715640677563099798345548694179759620934855802143346836738794909667167329768986261904548878465464796998379519]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 113057931008353217830333677419217737407684267594123748265497169184098495750711460652013834490434294144340982682926652750023718840143607976077488061222977894687330531443802837454049249111919825811919784974094829627598571669513397331730813204672313204539608790176896184834221259373254588293071655074967406602606892479801468901349552859202199830714197486093083270098800751461913786304184315661843870281179857067475222736198137852902307430807205423108365653775665313268581343962007008057970482175301458209285795611564505422287514957877400121937493272604461056371350775893362032597785383180229247522669150542763627011170418476069651373562723266920724008725431080273090181499614464958069656836298165923071599133375654291562699202220470382962996338149009083701593430881020542603459825605321994982693345354004140332010749602374879941511037709322280084624982952511037710816201483654677592802638079876010153114417947264821825784584743640757757163804748589883000611803274659158873187757243154607770018605230952673989090948045801730298403439344788423997473777596543719612434488900041053281101027441764041791675104868536701959110198893614116397561196521922827318896499620314838182534182885315045001540441723524448152507428252722178343936832647707580193873505202502017840804801472353446846939052747946596006266750635872583039910824881483252074794593782177056045113771919615157373075377942050771807843829881256507788469973305663936495913526006456195975546691881060971375734772548722023139628293795891120747509341690125951432453048302258366704156200266975760527683189679028671159523875893989800140970771786743177511021903159671508771296778887921619962699193710272251388265695433049190311053403926408857088286344847403465164966688347906194813033445266846815288941391004624411000109626343746167855286608558640402701042249047277934533233434471150094358285266057247474110867647437266465200249649999849041715009587387245941286449949288365961938884187664568313261438115493933489883647960088309840253853543511530706389503719426033839024736057603978292944948507572149610889353689241418106251776542549879808851283165006378109954650084322075569873863449853322180374525584321735895382823539619487770256430490557448969805371312836302786761980614764134864950689370381174657448131534834875103472000979253695206793522591674078683450125692851338947894703998274379806773402783881451577794095284768277998968168990590362095773487564784587256833932027808911363088236333713667678477103846005134089106993188720992449658245644892864875012358038442871057939009293830692987841013505900955054797902833007357047086801149144768812083223759431976027325700100069527000819329489974775295196005949285797682856699598481090015003538942828378060947841594353149582119451501140192847600157443858504986385900852518548432144856327220539115734905470257788367768558559001492979837247029355279285273523366258123797451582720582449413796027748756612103777434020067950632561318824195925668879109420413026987148151486529335485627591036899991981257982442426293986334275737820452176699640430587693450)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2384782972653897381345102333949664048682527995677135436541387164462738493383438885989927211337520263274291340811462520317612654700821,38332820853848377861036797125018821113788880289330411308347336798811397154901242420935439286610947478673898449184,38332820853848377861036797125018821113788880289330411308347336798811397154901242420885910804559527740230156265761,38332820853848377861036797125018821113788880289330411308347336798811397154901242420935439286610947483071944960290,38332820853848377861036797125018821113788880289330411308347336798811397154901242420935439286610947483073018702115,314022468434725911437613442048154182564158507330194729437981383055862965492950977912303118635916881781334170463742244,314022468434725911437613442048154182564158507330194729437981383055862965805292081115688599515225920128099489289447717,4679299420635788313114843399050149061741806675943653724163493261573640545706793363909554449814240373468408102,38332820853848377861036797125018821113788880289330411308347336798811352553410845359639636195751347746094618618151,4679299420635788313114843399050149061741806675943653724163493261573613307166460330691201423353100219931797800,38332820853848377861036797125018821113788880289330411308347336798811397154901242421024577015396776530312417093929,204451309927573929042749848023759367080447570532107475784180522001800244192079029063479588232120052045500175869102892634177906986,3046561925524084702771154761668434248573296823085955914619274765279859820055268409587191389991699520185465201214993049899,4679299420635788313114843399050149061741806675943653724163493261573640545706793363915599374060218698694764844,2351428351924378574852289566765885163811144349789677986688699448608191554362805128628070446843208135768211152629705437090250141837613,4679299420635788313114843399050149061741806675943653724163493261573651434742534833940385277801678189782739246,38332820853848377861036797125018821113788880289330411308347336798811352580649385692851142093984475738332882643247,38332820853848377861036797125018821113789984649629029411893336158439504197992326996956583501900132408628959357232,4679299420635788313114843399050149061741806675943653724163493261573613307166460172232458543185191376447973681,38332820853848377861036797125018821113788880289330411308347336798811352553410845359689156216207437875471441832242,4679299420635788313114843399050149061741806675943653724163493261573640545706793363926479706562853352272668979,38332820853848377861036797125018821113788880289330411308347336798811397154901242420935439286610947478673630013748,571203542558079628065776782110613899138404135247028042500426423531935218159968282743220037009909177493813,4679299420635788313114843399050149061741806675943653724163493261573640545706793363915599374060218700305377590,38332820853848377861036797125383086360611693785222883674290458817191918517027403809217005670918657479858077149495,27436395176856734131170982212677256631942359929512433653524315084351104630418068534742755491475444354087704528579736719436088,34401432907374064148775029999184185,21073691127130314067942844966981460488729284542865041191383792082233608358506436755754252271592358872614630039842643490482517,47694088416664124683915284772987951665518439515981729098470186799726402443766133458127422544796285756364970629018490834874796772713059622984421581023015431668083063,4679299420635788313126779703233004176686646359655952803035560277610369041375191955211649284644632144210143666,2107478102011045637096369159269082432465429426621471322660614356171915057612838323471659264504071821283259074055815203167510852643281,38332820853848377861134579328884770215417006978301565362467309794184143263170152321265711861487796011162493102591]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 672601255242817119992191979580937804361556691749015954618733576227479139387669548372999693934044600110890654372591250572659470327510862382505712394203373269903418402738758595395845375421017580846593786605731278059930188877060067127232702890311022755715649365644201571104907248603842537510360717221550791349654907940784683121453164764783976370084076192970093984133109395384046576058562171246435483855396830631404546028230298348467834254529186884499147114579591433794633775374472426688881491422171893867756808236282321065089718977817644156554292091530963109198388426023306769588659054320741562422281670767071503735152105885041381147263628757622827897051593314041520384356442985239372788368831154446352446098141949455394730827936737267473512600337295150806559709655818017947053419155407128749310366237400919679748192452869960693756624730180454649015550665915834978374192703868326079447602092129887905514664864395929928948842799155734295874058786268957960886455835394489489813183439129780684516090893174845731225195504609251608461529064961607521007987724868191420198800289982430798362915333170845385307331672422636575663677536072334297966495675848212017196591756420342616776780864786583892634331059070612863099798029858455100142064399430387377733066223455907811361838291078727384220000052314480158259254054899262755991622096811410822070935749264024468421639500474476604680134248626505112173892961464642923547283865557255648952871433776562039141761562614219348924767991080066361955168625459607602551475894639578377213270967112249158119565014870050555649874139394497789443404456783616508359942466804344123923631053605506959682910446585839085875525585332588639443833231028711332634530188813647099874909313048766331709707154390396042326214865475317891396316901273167627300438292641390571581891463873550364874299369602017383284711035739168166457972238673453699491078646290116856643582038901644574932811455845298340490368457084700799437084572533543185263163075887453923349352012056840047678073454275081664885916363402917684222960172345512632627630976991479693948877497481054558224130609920250897361925753900692907386418700819212162032148421073926925455283721682947380485187627604104880115946785834729472783132147509136085235968275962555797461997316728306598937695140788570176180875384274866729207232476212997399965256933079829071075623764057740873563493377556316065697419759732520230664558112397061577380735043155240146716336572883694591100359225108671373443906387008173596958908255253459012539005219148179928546581743524794239226415846194821001186027510511377748988518311336483771223251299056419985193919619916299300612509940808627709543064798407151143982437669974382119386996661692713530462693598527134183498993417757884555400994374124621367240973468035249736484455977538263437451722718218554969564103145230295844906682039369241004790841056862688694216884167279129789907829835189514578108039937082788916)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [571203542558079628067233850492310080161944135700189551151801791700484502120955468624252182760341054269953,38332820853848377861036797125018821113788880329773622920961386905501017199829694518854664601265952491049410734594,407602834414809242729872357832985524117407341959166294382898507236965495614136579904115172150294494549271146613811715,2297891170954205177217217210891,4679299420636188822927182550150583591331926856454615794149699933559478177466586860106699069311865287130327564,314022468434725911437613442054619506120999501983633538796815184526105897822382378763636532089686406416561279934245390,8367254154674338953984342285064029013476504162779083368151617689550829721149965271355141565663753323994982927,3288119874385482498208415918608,28559851261624356414425208422181395,8367254154674338974356194685947609837090171719680890905407995152693236935347028733233649894802425467351116309,21156363473349372441127789794202911113395856645405103066764892407839446888515749491330805564993020532485685514436049134266903,251163716889986576112156301470792778177671218934451026594778851348948710127896616663296538,38332820853848377861036797125383086360611693785222883674290458817191918517027403809217005670918657484256123660827,38332820853848377861036797125018821113788880289330411308347336798811397154912541102417272079436354474642805729820,9266684130097567237067308986691521820288649978739865844586247647548942766494286306638477102681068126436108830,30659633409422189466815954769555523555468485786053377210791097115374167284354409605663,233962301564951795799764016896077212193,36664408835248551948159162307660655202126579214719224344081459831610911269,173312929573678059037718853994110247828706694102055313131363124438910755014251361451719475076382325446676220179265614721457433152,11585384217219849888258974864689097297588282074762708743511841789360976951148377443264286746521772619711872633975107113514060160184724134,44045426392711730179837854327000629007631027588987285190063281928647279470532561670014294714787873917982189154583700366797480,172635677713451532844587785969512124323670298975150417439705448506528168653643963246111843861050271894179590490741603014755330732,69726994941171829598006542977907440913225919994221208661719523976826443539270658592872229357551201073,4679299420635788313114843399050149061741806675943653724163493261573613318465547381509668827038363211626818354,38332820853848377861187552708603940479415004939737177053270999738067041860467449952108776749336100506835083176755,3105562693093026112731862863366242177953936800955923969880982173410230931254323953680223547019480315514659663967118324821504826059575,3339082419526117316443114355367817413569800945329490283584704772495782822960511544322889521324325060901098119298732370744,1677031144848210519088537696811544634075961,238297375529634657309087911794763237224557540449674335860620796498225084073182140783424314999207394453118714363855523435885210492,38332820853848377861077542321547404605001490499026102773957868679161497010036726554628339022714256038115550538655,38332820853848377861036797125018821113788880289330411308347336798811397154901242420905728726701134045597680118689,2572472061417439805127999464028369365557677787997567708829266978977373202617441918917405300122021367302334502488368065442,2572472061417274666503765410406287062177826327041470239907876543931583387187839898490163917861901804625844596114800618404,38332820853848377861036800607374242063702837274493418917095159110375876657661460666747544143373776422151232007119,172635677713451532844587785969512124323670298975150417440147322053795733078505470186904967713746342870214244867136339658502417361,38332820853848377861134579329309862429888432021878855768669549518587410346204095699267444989166349610997189290962,119640661944667792511388554480153308115,1045468405533312378395342352698380550450136,90986729190594058396207951183298603783273230937049,38332820853848377861036797125018821113788880289330411308347336798811040250421262128559057635421564725854226983900,56692574935812343229679578661150687762374854817398315184308061907970741398576207529386498955222146276722192685441242719248514093407392474573013707479873869821619199]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1434009355470074282055128801501923683956523065120669602064931925669396187722326904545331510280251111743735231128289282701249805069933648021316950510380769492130189503924371549108721826435518657612943856936394010156025440860275362282610507448361193853120602747661686140021418848304670114417155674133712479862296976612609162009012515999407485429804811694355040841812852251637138204900054014841141768821788182558081027717760269793510417897232798060536970930525686518710303140295943334416383298935392563823399211163487531767919929052523542086682328643279725011629601940775580805118439281633680968169611129953401550041715428540585060063373356649400528653608649929835732672438238727883476627122893018439560430325426797229903456596773739294490996868407600577729026277387054317596853181633517973084269743221522893187307374210571791469970189580361677924246409609183928032407644810604772837725380320880382982132813460292039993942691165417266742829586908827487456968690946102512870168996609835051378197906106966745294867135188872744615543888447272419721608533452515215561170732611607453876480207770380342987949908802633742520894530738212252303354041050194000632029841947231019817835053036308041423767187033927322234625885134528120389256451171268811278582132802892279268849601353028279646998011425298100087692673193976425399191344180529653281083749670832923278847388353787470566758786713460247210020378046716979470385110845546354281515744152645168212191764655349537949628322264872335999303386479219353231551527923268519024375861275801733662112050376288585850079413307373634106247255226585596697163628512728754635464807910521436964701834345010087068930047500958843248691573429504447470829883951274786306269990698922531823983799281045261631706542798275418412588935630621643022608499762900668207305935072428554534461228253505343714787845403728478065004875464079938394350835323041016807283850252166146998627028040806783965947455292228917529798230924102233837191913339397818946551163790901380004625229325987195089145967947409821226289041263587897421990082532004344458656784821257780241587857267304562489915059864390334753931090136068984760297325131719141906877720949965183366755771200933571874926580758874276737118809307288698378537615610521734588403773754267903078908129198132757046682908522512601411361290908385755768773316229018692346327687260940646844128252650685836748802018999974853123260031590059689607545544925397097848100342555419988466421950544385710253534651622322016583099175396009700782179324372493060645372588359154503031511252800848178883136799391801637200244029169274001328885256339984853555564645955268623806360214723183622337194225856883893794743009001497250169623271511017958182865212034130355384601463970942423289793120685743604119089779145974522462873855025298633422849764158074337458882768466585458748567375958168751016675328815200572297376603151225412331157860695690316816357325307497412249545256589089061013169350318681794352060490479191920352904)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [571203542558079628065776834001753360982281525052985830859767781352637359791048511372451500514838663244970,2040923198611153421033441990669241614662238388230126038074835337945635435914512989433274233422906446697084762441412123560783479155888,154208865999145605657357600560555240629,15577732467927930598208705726164154,2582563900555343315567357152604511406671949159341305676888982464309617816251270110055811228666182411293251849267422801087,4679299420635788313132252262507259113083520053634539800751468320577341595242366176054679246534596304929139904,220661989465836056652273226418439171266,571203542558091851776154406826532743343135741137762652255034563957338538245350138817862744711768788479171,15991866165975180277828109164777288032624746717353706382530616899451470620163233470901471871662468853680102340441620388937962633392401607,4679299420635788313114843399050149061741806675943653724163493261573656879260405568961845616041375424374222025,11585384217219849888258974864689097297588282082911847477492282135313750972134153992489119406636809481297220609158008040699219822656990412,2248326416552882041053756665037,636942899557788708964002997501881727308242189704254919335150066122142240765365424435819442429929695635725243772131697469792401758287970686127297521415990487,571203542558079628065776782123278879875959845391548612439636542976177404160147787076110256725321628888280,1846770651962176148012068434425263258612990762499451129513727340850099343923415772326238020084456155082247674856942074571431904128220,636938805896519536716457321049985445795367728716261437298926295996963333825022142810626079653368444740796985385692827195174270907376557005475918793574296802,27436395176856734131170982212677256631942359929509719555536480947377833956740773804637021235642818368281231676242583426804967,27519027172955515206039971626181353011920910514880254707947062048594989080164399956757833211845177571339039211649902359719159,141425327583170496475164699037554851301142051417411587727796894403273865087006543107417932365853578350258612466020365731201400565206094032121,5084118469952036022996073815011964366439232300292699412906957335941440811579950842976278717122917680144693414919550381307,314022468434725911437613474650677482990067624726617847477045878549128697409164075341540333868999857495319393767369995,8511596062155067897251580580840589971843218151739465889123528618704783071187792063349070110436628,5229211064615792623674980806030,207355873136287701129583711696409469534232030340894527127027821967,38332820853848377861036797125808045180786072019486515966408103578019944996736506041834079370669682295893796171242,9491127817280881653971334115415594664147015343848786313815806746437599268928058419025234542258817071637229705120725495495476836299760421286269005295,124955209249291711247698683336691194627153516677574059290200026310087430963536508764144528956032855537,314022468434725911438247599875042716504509010095451927190378865543147387445182743485449930944422072838135226480831999]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 49732380909416888822417252087932293636336295409455231425643336977115113393659140110703295295032918697774361657282394124356045103305002207438625067435553434745126400056090489934431581024612386968785052021589830869624067074771707254599992808785712265352469078351001174531938567466889172797625358463465269895481906908119559903188597855386600198367291769663024396491278813200910920877328596783005281781694654671804684104223151271039701685918117984044869563998226175645108206070165310720040185681677354902117645535297765979032035267236086198617687817706081828316679593640207429091663843995927846282349740331710781927796318247449973809008557482244873148652092953131662486364485045050043799292409957306576242794537508221577820079259450593175556618527026032539780841249501133854610613488653668540158411579656048226798679314930877008953661650358439212358353037740051349381876781155471995202047156752085617476061550940078532700362112677645424508914350570439413505636974047149412907415829138428732180977768323179639328239644547903369174252856730711946186030596172407520233784177142314684434577326390811675584620713415437573153428876776301543730934761780181702161767427789496442519531257304484470388443686807136369719517716739921506913914082814315318148154057180252519994846694486438895726052085482354957936258342693343247376366924000390432794109401859868545749489966424725002776029395261787387052135265994294029423518046254601400234427462899323481214680869063144915060547475542192826269732090507251429505466825303505439026238252935413359155759974658858751079240886120805505029540781856734049737502510232918975232321022400793780041531235622348206708069277459861569204371472063463395186439624758353842152962357567788785044062010997800224051665494450148691064251248245084535139223280794844801108182023366013992705305395940082604427495441126152410032034591438112164249968879741088006579990861687532337378127462341219095410018846589752590525032157576896019117951992303049171756449136567378349391178816220436089793483829272823462486929798867095703594479965096268832297982055618645351429082062019638206048766391298350111559179969925595029687889090198019208217546375609426055329856692526047254124080933588847210044959894210075222735327567736030750922033285578702342780605244667016630281802596765325774826481997215408405350488346377668559813753076844872121827573575017725666673540360491960477095608895307674962671530544180807086651628536281376169794798115032913518554444319101182164987700938648060360855627194794992192127051903541499981730413488149202525094882151881062593214634245292082105717889774783056737458514327788524410369378832677559546261052471010932399419938668421186653420334881023832674277325948751855296376372611051630021696887331120497801861510698870547979676110602639108294358832467524770119559295659835491860721612462422396241302177317856149634343511157150854797133974465808677320877559136883487879050236507717724)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4679299420635788313114843399050149061741806675943653724163493261573640545707117912195534779399207224061570593,620619930414066897338387916886994883955895726197365817640699759400344949896384058663905051685930137512406973522488907,30659633409422189466815954769212238564714995448281662982320154387301262854288161943130,149014967221904842112231951390600376544556583717191277922885589141931811208867218238469343521049980510,25453227270485988334315236288812640428801336407167895051977980984975364589884649368143146978154900478069850892803001634893407,3107083407041746622841215367286699271093913135640612188962155881930480631634799265585769487930824596080678650839052693088,3307912407461527382483278540385,38332820853848377861036797125018821113788880289330411308347351765319672467353978868459706073207354178814085279330,114631144850737244061954426184623929492094746728732032215973257221325778614202951162394019160633048941548287435434578710895450398837151215205,21073691127130314067942844966981460488729284542865041191370294007144551837603022857191387190069613268332469542326854226128486,172635677713470004038977125988430105127276535009405690045043121855066512023255875452212182843988045581507690346324373053769297512,571203542558079628065776782110613899138404135247028042500426423531935219539340521027270290646503572745833,21073691127130314067942844966981460488729284542865041191370303879970979394613767259554060039991603964028875180846515440692849,6991154985080296047017847865662871609447068491120167893194671208874872861535861663280158736880966286027370116,571203542558079628065776782110613899138414010283240699459079488628554758581663561248882058603973073546890,571203542558079628065776782110613899138414009881506188394331919743064235496372910618331310158274864721547,69726994941171829598132524770997640933846765225910661105463881720142660472945588444272838842599452300,4679299420635788313114843399153900583943863053447968114742126637900083221695357003276951702122490287509057165,571203542558104073992012324806583746596900429907049281973429617145990804393450160891616908401181359976078,4679299420635788313128271672942233536613112506400393265555861646062761084527513347142328763135669744336744080,38332820853848377861122365568068291285507846056198831624774428853725715499349780240107371618063272830505247157905,571203542558079628067901872663661340369825850588172987235116882161108942165048269019521435487474313965202,4679299420635921824547693468485008064515542243954188257362716688460132996844936720355996160671559014215167636,620620080794188634712955822172490417982183547328329596313589390427813933764272099041986746836889455611122917029555861,620620080794188634712922447375054214470549007168204163294983311404617943639955396896224563772811937443287720909713046,4599946617810740662435588970395859929209012479177864626181800655603994271858596922690831738771802621591411205808144363160,4277165383049877088728599073769171797000482009712317774305204472127317179278059398978318420847367513609573182087373106844,4599946617810740662435588970399925546666662484977484876068629644011003564676867244296562622481867692377640755511221661342,75759287206321854823407753874722117329566420064730018615868206437776266475651838652587959570107570631121553174175,690804753951394562068128007446108182314730191873367865238617736455812276868189843120086549928937390725384643981455008,522114914923080699307690316622213354103799701608573465510361053719344295954218901667880278907851052600247692736704161,4679299420635788313130261876580628440876456379294772416310222352857195537276877694235917495545115071517666978,4599946617810740662435588970387709298687492485899580066525151136894775959788681194965354903094187293279661494096617385635,4599946617810740662435588970399926541313135304550769186833125937652683765589168838991997341150544649483271388999962439332,4599946617810740662435588970395844511642174755556424766232091425807860032481921514454822861465469199328401793107881995942,46359122283477600367916233262712052210227925493731959245442504979890220905070008823309969867635719443781971990874025021779623,379773929746248502213969782888136831333007752650489832547379045502280564045562947407726056698688017609112471725581593559563349672,620620080794188634713322944944287442427283555960966395307570662254220741047982753349212785645028939626743878677278377,111665537358878374140886051593606704810,4599946617810740662435588970387703330808655581124854939485653586175417876166512058107425623484299337122143990787816402604,38332820853849744993035311226393333128284781948610086572524618504901961025054704660838559214766995912872389881517,314022468434750549451398360836308456378475386023375421717462035534641683569182873173086507511353525728120529160875694,1287202231928190060609533545608692874182551383590776496,4599946617810740662435588970387696367736940562733552972436343496047468367545671099309557878254635067067377614473616535218,4599946617810740651236044740103704759100109134756235043722842455332312281977770156710468689979481636289203983695153835700,3111244093995536193419835374457514383818054182405600986991748123056390424085570458545602841062759622050714594114704725274275833032374,4599946617810740662435588970399918583594843727728961644128936848554643071935745843446279805545605750657642225968443666104,35121170814043374185733673026889251187821663061866559024711681323418377713481893278131990785880369770041188561488233527094970,371650874001753927430048647589045881283886576401924603455947505451351728235685814056167324369502329988547427782126562201202437820,4660468099328402580265904833840379395558017759715173734709985802948771867735320497557961290455206090190207437626784460478,84176445466034818742633937408837833734675920020157163526529119837577551289733893422094560970453231887927625232063,2528847396715896609625373482798850290638425617407901253673352727937879364205571963879641259419554606320260027159112535486330304573120,522114914923080699307690316621218646944812946237866435079262501315995432271655959314116332062307573092284444241407681,314022468434725911438881778067816076018708682279549637542138182662364884717161251335336297709135323084955391187070658,1426910071626897179157700441500650864271193783063305605691332477111181565006729065078053413850305080432257354548541967115497025573723447635324611,571203542558079628067901872663661340369825850588172987235116882161108942165048269019521435487474313965252,4660468099328402595944118029056503296742086593174754444100503238959727707657229076345127270229246965595423651902206881478,4599946617810740662435588970387709298687492485899580066525151136894775959788681194965354903094187293279661494096617385671,21073691127131065656707378226670691127855942526921328336829128202935166732511457595642918024820490580179207618313422840639176,35534330794537279670159826224648563633412528477799740363679167099934436124196657998806712685170891200982515881301602418077385,620620080794188634713356340113577868282080280042295945992325598932670413628202851848050529636489887577186747551952586,4599946617810740662435588970387709299658893644539328822327057385311216820717945649731958937184805784493634950422874664651,33716426880364095821214186115252746007078229202208489254625468231946109308406677365746174023249198913141880480582516565192396,620619930414066897338387916887990076819163530016051417782648527924670787954400899221983524225913824588650196653682383,172635677713457689859746853638719245016956408133465969012422549633988485248551902339019188229204693579630015092909093697292971728,38332820853848377861163101314362616909366793416124790459846620710956939462601741472448511367766124235423737818834,2351396536292164458612805950251466423975774135285264674881889037141796924073162829615885187809413697421553762041683879076422114979539,5084119701865993295572361784005412272847311534337806365125079046880033174659017826232992800674329598058300139256932314836,4599946617810740662435588970387709299658893644539328822327057385311216820717945649731958937184805784493634950422874664661,523346227616718026783074036640759862363899163172120474555097709356748827535313656860601604545945675347343714096885462,522114914923080699307690316626689263231487780725404256451788317686511838532800587689537993371532378777758167631769303,38332820853848377861187557681836304577281426493559658521479400742628549833944624356748545680931070632168838508249,5084119701865993295568534095237040510009950433317871350687423369969032138945000306086953974110554167919797355641909128922,4599946617810740662435588970399918583594843727728961617168990181404003277268730756426649131908461328117069744864833416924,63734730825571374260322065788976609264482834889571003655588441977562862353813889818440560383708030239956850028253,4599946617810740662435588970387696367736836811211350969998480579588334261573750225942462962849479462859062205731343281887,2572472061417421457139071309881583288573002775416984920536416173922811410595812580591988107472779451090669543669798907616,4599946617810740651236044673333739526808324199049122269048473820426469338181213737374711969481258055331342126195838922465,38332820853849744993035307247018136265363077818995049099056124915941553291392700758137485651438178697817480081122,562748233813112505995353076724491748659053061197424839154306516899474046873157383002936319984661343978209235901198051,172635677713451532844587785973066473537710679021077360467493093273324364344850498217916564694779764223416758178311476374579293926,2107401603209532744812439991590981250838159769168284371398402757963940995372079932125520257090970486582338799621665562775237978861295,31403870815759026816039518952979820769572753957039057365470147719576942596633583711728095203125754848592229159132256173928187,16855311718504612157459892270216695324008304682200686400427434525972535851969787129967752650469118,21073691127130314068001083525899755782509823866738718837758623014389998090815618617109446551590688265787042085061292753792772,620619930414066897338387916886995430331521664683667013739361053515037443073307542078145403758170376579237187487379206,51227256317484019389693255293632012952562586619919685742178058,38332820853848377861036797125018821113788880289330411308347342785853612706286449425020093863036153707669429006092,314022468434725911437613442048154182564158507330194729437981383055864792370035758484256253995336923846602780498308882,371650874001753926678459941292703804535775699856024525217280462511048530170524387104865990259621114175171514694542058754253369110,454392716773027686794453717952901804853596558640571688611590111785358258904383191950103024095440253126892084680306456,469168469096675616499058402808728402044063865267889051855418010824958258274873593946556349116919927596785394402832153,38332820853848377861081616393985874194527506467446445121070446306184671217407935083084989515302142368712088465179,356906479463473988406077912795259776796,939058338617239503355530659304439230399240165201772807913252923134862365225429980052079728581858761284727332530864527107917791811629658094546717,37684467386427220017336701612477802716230907655197084801341577731258825943298026797846268671626913283561355994236224912076574,203954490790359706400437605259501321500972823927478395743037260307460449457042858806714265631494233013226608529772950670334634403720939548458,4679299420635788313120314501174514621244529085284307374699833558494777824107136098979535724991864731693330219,24957435293893301885101299807587813364312447574720150852561098877172611645892758811338271866811972758798388079242019904532268,571203542558079628065776782110613899138404135247028042500426423531935219539271196385070309351109221789486,8791782976028451363073933329756860756218451609909760533639522461914838504806769375071095466694254420351740608469580794337198954913107842773366714167,454392716773027686794453717951906915480464690389969873704632779723987567604535702553064456465131592537803728898600760,5602191143447812361035604778913346659912220530161567313109344862396411530337223494974205847832896595816455671902050557144207429706888812883579547024045757280057,4277165383049877088728599073805838444513794356383095763230340697039775241652824366005174216832603185027095152433324732218,522114914923080699307690316626689263231487780173237573949723626713602133672720764154225663480932500550796839506521915,1414231471828645395331045876360759501310070882174804639815553687402419764144245315249139808756665806511462761256103183966892766375762,2107478103664462256343685776285495231019732001307621344936946442459318163459907433922098429386632670447505424132197318186913335717830,38332820853848377861077542321547500945829981367157225345327260862606224588748535484820110964797721531264538882024,314022468434725911437613442054619506120999501983633538796815184511139390082325938368404253332061214897557876099887086,21073691127130314067942844966981460488729284542865041191370294007144551837603022857191387190069613268333502578013779590754289,981010510028996298437025456094693061402135529623856702906530058955521686326958367141181565451071310688629280964137613839041222131883554360294051969711483920316573330638679892872497625158285111295]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 976072487032641208973128108366851817589770112136566311234859838918390122756718657765157326167092277287048294657551544999713418926563466590956498819743619591940033427730628404598246442540825113662798684041224872094449833549583359387475339051583785121131437719840535109912340281316798157437515920660439965532495526148327230737522677829350315243931221987515817334813917940238554461998448613748711479725790841743934099022366272087863247765969856085851127680449106139753495129361519684099429286049100429734929130532435270860858420166360097966408667198642056892442544561942992702580984473434080772993443979715246503377646837743329740405065258813498911831686203221115730231872674908987104899044975584798967867809243377250473635386257442346225047895013382496350782778815073085954974855462771838400343729033214605889287356257319453516316676575238254194543628785238623133384307882529479273678970034127504425155438580642448962716921751727936215806687035103072096877855163247678813578647218648236514187262949746976643964830488464530761763302843067727949780344978317493140743503453684262899541957413297935213633834299411467002149471522693851863790426649374633294443510303773726553552298588243614226117724280748597422299396985326873179376939964899180424669946417976650591158672208059268895401269558748530810927015943311881450000576780331808395822746976452839145543919576294687017855239923757073751963144035575076174704118162368899791232236461317694498902932432591279691945751742515049388992127126295807437932969525818720174613542765034326091109369520289909861273186460313026736184125695670036258591756865493503942382116186344638001230126734896304603072628013988845042719609538167414308824251357863883085607324646271304902357543910780962210214840623356705367696944611786591427917991874821291880753937203312065927844400497816822615212369070726516795155016454581262575185636778567521692271153353053718670080059075043408491228533836325572020137405220608590684627326448452756856448351488894216053803146141289857943688220913184534936809739001178825188471471288740450732647732694729651360128848022854847469363110371448655524870514523184970660851802565744687116573104433685831899412382363784178255857841527861657922406108696179736928378931339086691036782479176161617434038484717300701224714480058251933911111664578333909377772212318628412660979702001928803220221600229987215259379096818985551131402673078137489060123397615117183211351401295774277158308303377979784533357294758559299136595043754499689876674659760613380341874804745479337974098761929935464267729695439625646704128035289560070736707862569881930093580757044983556289701789559376017215235360740763473942969164411970896508757934658697596449028284435734749728928274560391226597757645323407428155390918658064892698354595938785853185202822597047122760825236004862602647529914828575842194583570072228466600716010044950896789752467662303887188263528626183431270072944720184615414667988778641455891389151371272286570105902759912859704427348564492368687168854563034096690899579970672207389793032363275037146108046880036583959205559120745475504314418317377722535009061809080830921024891661510343262265826012019113830264400113680246028856511656319348679517764642816941930214997543718368934831701338035841286522333574421683771779052002344323809709332314014443282148549)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [172635677713451532844789634010343745014479000768134871587703454095223216998614837560070530606283111767004089554748210778137014549,2572472061417366413172286880563425555815827730912922031937215323736601482895998277307127075533002628195509936800107966793,21073691127131065656707374125575614754771246835955670312600131473983432442465272109935170450649036176232853207772045106065763,172635677713465077735908666397738603986450727530545832439651519810610965544372834742129196284917564556869716065220673523492696427,4679299420635788313114843399146489890232674807066225093555676706301262813659987539751775454994801107442708914,2572472061417366413172286847196780740944640024676502028762628538893526397360407518240514550601742624594910865949097832885,2572472061417366413172286513436579685806670816975275156290964712723660511099916225178040647794261221128053276800370979256,453161404079390359319069997948776577579530790490641967092713721485624611724771337529165253995606198195112361641226712,2572472061417366413172286513436579685806670816975275156290964712723660511099916159832526462915881565322786282825654055389,2572472061417274666499663681110976007836811996477730457699168331542003911936467538524971476333939926807932859598636167647,37765394689204368691640467370740615987547767345031824110484556305788901268463721293202419062953634547372522850821804671480310,11585384217220758920966786884649492476068147648484643945785551940356632664060754667183766559903571456169346750442865604470869843469513209,777481973821214368403946849520753830590153692549925437814673180018944713828799349776952026457798434696599986450088215885451091881281311222116863]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 21944349167191409218842073758426556927721698234671120024650030613010353006474060112009429723072833345969485158829911887037769539647987366958150738600776876982226094876990444537061889617227089744819777049022424395153447745810495756168925557131043171243401955298874501932685596405784555340639285979830975434948819248157586368110581033610655769559521633932375978726522602043695805288043228107663867968499060477088403149010785964102619151050664351295964318053918829381077847176588555548298827770918277211010303835371082912326254114867406103653573223685026401225246999216957101174786756171515207313279572182736217798394466728570313538474290605348032762839300938692597597286084019278019164191322590369982781868287117650018952324283706064765085934046401935546661168382810516532034342831411082602559960612765645413699621150906480734159422436475819639572558465331692040016035151456888687660177916712949696837020354076447581892963043081714417661417367511350015441020967904459555289955771360402369653397225915223576688947366462484453647051910756878287546254039174531136775776882278746115714727669779200881979853742093350773333072131454925312500545754512781959411968449400887986198815734109392198671717548461665775450326848943747970792014258566683506375152614525462414856925221498268876105239795618120935867575142393779133905342538167234414104932030181097783510290591569042598205530925977815388762586863916837478079505419806972991903521228293840948880633362451211788093226792596908086438041682255026766165455390007999370680759252064156450988195045853385489753682606369094085086695705357590701860283376805186388744651387309003748955943584176989007435305532706064704572301333811586293404621723844313072294773395622215346016409364021071517279672872293522342952395215266542365349720543459442234405896369103463164542597277782576090719241529483664310738817811235768420934171762931278385329423109900975035973187212618315996927030759157612171523011162865598376947881682277206081731792749328761785945122859711801626805581297508208118450369664354278271877842447854461923489838298331280912424920044897516560191227014967820478800185062998832849035965952557899086807911051066874773928770804274557245787806342705938102254751659927524924034208156661928162987884784199526187710003188159074581132475540616437159436672106056913777770658550626396609429739837660848680894675415440228696317092961787920284993345501129497124529175527783675143117479239634404136404066191640600392468230573737130640492875917296315994378442902451245864211894033792177297831051587746922796286823089148143802922483307486393229558134298483284746237220445813788841157975460668211185295549020372367897052590786059848793215084423310777104748153487465953399480981340014627200510842279277325756717450519943442961899479785513509596754643160923218737937580)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2572472061417274666499663681110976007836811996477730457699168331542021871599917687808948041692774235759356974129177801356,21073691127131065656707373852169241562329417018326660191521188869884682781607881680815030530889431884755642745901270494720682,172635677713457689859746860353852009314555021588438287171371089476976465371214993757842280360168187351405010433533801666908893902,454392716773027686794453717951906915443409411588607634638929754656252331697760432860156453340589998060042860812677903,571203542558079628065776782110613899138404135247028042500426423531935218727905483967369558975535095329602,257260510499395219372115375887339164119315115554378823566969525899891974806254678158072322882895194338880697526499222559031145289,55317554208909955971566161858981515817813817198564693248622280454788160610934001163228180419385522240614301807517,55317554208909955971566161858981515817813817198564693248622280454788160610937325612490824029015177901371159589818,453161404079390359319069997948777366803597787682372123197371782252403820317225547573290804477852852843341992475866104,314022468434725911437613474649682532878892812681271620692257926301915177503851282149669219440112764081864849794118649,28684021986003754159550250289242515298121798203543662022040864924604459634381931152282913467166729700829888081702778387642020511379565914017165345312882946931274751]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 700440967075175284185813410992641725161856197979554312109505264269731852353875711069369071811123397749523466168077548863417587078251471197183988152474256446631823662540285706499150653971492914215334364477562471693665063141136729035823927485061580877549796352682432177680048972272129892560242272258552699884252691077715599998719845149610920475834521645052451153161063054828623158261273419534708862191893416374458036700823105185004658040515632532581860919943399907350554704982385380463096147021101170764485643248710356682064202128045414478868970822273745971381081069639143001493055313353578098588867012686038666780242135377118988273406171431402285765932765500432279718337926521901424982484030825031882822998867694135306655535887924248397831019049239534067029580958148751559696917306109159063750894849828674891569868893111047629195541192733755240681451932295212660572830166530787439608986827484098700391957507774076054171768024472800307399867809051617503571662894772082412029557128915414130247093794642651265618855407425252549947331358916610214191357754539241168838075677516122602831061348367735424834043533777693583130584366182238250180346674125302685914185934669458738410038923486901397960861517579281416999735158232274611248706012253622788483042540961911051455945664777795907075727407940716293855181893587538351663743096569622923967981900530547403476662368941923032631404471881838057519373017273679058712230619887802490685760748521504479468415572273242263487149930142745441900955965357137164232118274393442153080919898060805441717188780958715297936074707313999792627797051230990639713449204314162489168213040279629649724271509240872535498232056646377242044740522879234080441819568238143607368755492299611301331825451441376176714612558118330478622001925910060664634162433703460185278046480351091070693896499766839128734252640873653493240021593907252903485913385609595912805399712330937416262181493024313084683840208404745774237727389983726820652875310026392600081741921529117248524152227950469437305317414573134907654671706645288098409418383559614921659193753062435510972469655089279829776181069201519076915497770739027150966484048622140169207034246152523365796272783233248152626831662952180498432169436987291370730887616708218418255304997019646003698413325838340878583366937538642626033106779902881208851950447385004910383563092398315037658750067805493999668359445319513050558907794275825947992230288851134666931195765547266868866563045219172129105825440798154349438606252697802804891947556304557683269948300749869649936256663571186977080553113972505348622051594494667927852381500794577626890721291640251108483317910131189101783385846545196342823245837713426786496865597124742659220600105855430971221837198377628726863993588921326764735107914976739855897664412080190716345985498826721140)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [69726994941171829597873142347487048234668473540896977844290334903800685879871274898360541867130598844,522114914923080699307690316626689263290776949911550288577604833994846413018686899678326455419896558782713425519818173,4679299420635788313114843399146489890232674807066225093555676706301262821636734886677793782770311558217184712,2107453726481108103645597332635029866698021049098163140752163436119052860207637265249689408599385136374489450795199883192307760084435,314022468434725911438648142263546368397421461812459790722088805275906397405047243992087188897766219146742855404467710,38332820853852479156581984059429062304621808653910695371870968630435637931418451079209871927709725613022788498943]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 296237721455240214870500372384649870204360684696261211292393462446913317411659430306419627538648682656911119796643575283385519084115253820992338209566642288933628906841665856520174787313689791716152061936140805089032180438548630836951045129975772903851467413718302120322254771728462108852320717251652172617426941421378275282587484664738010233382748947514754254399054999326613359993090301016507969387619787936795278479583461986324604630700071494580207540987310361916891400091985264949634544276055085596405496748960024197635070914516792345208484658815856710052851980590780426986423536270535966185395699788838957687434046596623776622335002053757073506027004518079899882260260292591340708675129217234488372397048260062274161056606340089238574175443012672104686369155204595539560319815299954589683227614837775761710001251756740914598326282486275866448618550273035544455885275217806986030357316039581440589721662919227217065773495831504736204880548609555762116318915559878612452699300858379766147428823551747701973856773453867249061329713276215461938559752814494302248365746156686360525679009846403647801347970754472815938260096117114485286622726384118287866134843722408350128053393449244384618145011858805091703416517468694063046461775217495588997324085369106610963740656009483542511991703911134325365472296824623780802593730656377612018705478379032018770720568005370010059736313331820348645662829670729017851172676703925871975364948000369798489509937924259411881928781907254481782350640018925859111996525166758377901958033595158668672765635061924274795841705093245352897580810577922003837224583313643843739260395393620973908514721798704986928508119121889559305986634613229419331030503048024624046310876848423663757306402420195084354280548807875905683180507757964035314002816277814135792736798212071756250043641635604017017769927200545122266486407306651724413961233100662807459016590069706211807374835597813953251727470693335280264498250790691460094290285006983546195872719290033234265802940570450003033418567476340590478092248028183207835146865806310960319266183442224091738302944694421772930305812445935014088499195166765999036377711733890835304519784154150253064095636420246792814033380676699256959160037730649734053514078946555734539930797799648870943582421086258113740093746931508819927137975286719240617036412248638136930915986505593598632139598469312689442200569381584883662543673826532800648996216771251017547190310706422117388434319334556100450834562285412909173745428832887430536443951385019603638306797457939778608172845270774796676926212508960939411906316275911130657404574336998613195073590765758878055815592674628694567400092619281058384779793798295657898065644123463530251602430511900948753906636563959398036258078495725675557528013536)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8511596062154764355209123821714727567708553899035275615758097522436607154607300203177139182352041]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 170 s19 13824 (Replay.Compact.unpack 170 13824 16139102881835416495969158406507486973991529982971860807231894297892082963308266259027937965285257089868873558870470452532730280698927848924824608403256736968828781841782443610707191706278962406231516851020845201573542693536170229286979612982418018012341746599805523822245850720609355663450534870631218906348786770193006190569212497462821512837563892544791730902575344661008288853687737094056642712680888705696036896104506803133863509003840834813981101938684064571838997365637663185142097138145753115102543789745688586928193193141763414228577906739280828314024826566679000608844349628799335874401995235272522131496830006775335049571651782009865352366508424172804766521948513669643336062712288653089037799419938343551360506803848824940344515235660222723946963417595453432643814698502825704488858708597331124685123824243810170215136403367963821795211229547765693593996428081838692550371161793530257083988)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173347130281599880634213090949891750371078697078136422800826285972389896 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 13993
  rw [show get s20 13993 = 62419173347130281599880634213090949891750371078697078136422800826285972389896 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173347130281599880634213090949891750371078697078136422800826285972389896)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b24 : f 24 = false)
    (b36 : f 36 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173347130281599880634213090949891750371078697078136422800826285972389896 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173347130281599880634213090949891750371078697078136422800826285972389896 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=48 ∨ z.val=72 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=144 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b22,b24,b36,b48,b49,b56,b60,b61,b62,b65,b72,b76,b77,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have b8 : total t p u 8 = true := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  have b24 : total t p u 24 = false := by
    have eq : total t p u 24 = true ↔ (∃ i, q i = (fun h : Fin 6 => (23 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 23 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 23 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  have b72 : total t p u 72 = false := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b8 b9 b13 b22 b24 b36 b48 b49 b56 b60 b61 b62 b65 b72 b76 b77 b86 b91 b112 b113 b124 b125 b127
