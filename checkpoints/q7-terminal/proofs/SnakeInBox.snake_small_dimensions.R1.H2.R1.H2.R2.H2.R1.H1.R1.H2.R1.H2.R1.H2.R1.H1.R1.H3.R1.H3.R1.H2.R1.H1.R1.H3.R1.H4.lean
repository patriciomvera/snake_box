import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 8246941245443) (leaf 21441080778755))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 13745036271621))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 14844413698051))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 17043571204103))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 43433863553039))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4210959)))) (.fork (.fork (.fork (leaf 79716807745551) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 4243733))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 13745439023113))) (.fork (.fork (leaf 18143619768329) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214231765019))) (.fork (.fork (leaf 85218258296859) (leaf 85216110829595)) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 18144022454287)) (.fork (leaf 52231030431771) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53330676293663) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 30239724216359) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (leaf 4210983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 57728185999399))) (.fork (.fork (leaf 57727112241161) (leaf 57728185999369)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 58827026571307))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 61026049777679) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4358447) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605737))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4325683))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4243765))) (.fork (.fork (leaf 4358453) (leaf 34638307680279)) (.fork (leaf 30239992635415) (leaf 65424633258023)))) (.fork (.fork (.fork (leaf 65424633258007) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 4210999)) (.fork (leaf 31339772813353) (leaf 31339772813337))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (leaf 35737953443865)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 35738222026797))) (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 33538661785629))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356244527) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216705591)))) (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 46734143692805)) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933972287557) (.fork (leaf 4243781) (leaf 47834058006599))) (.fork (.fork (leaf 43435608825863) (leaf 807196751205662003570263212038)) (.fork (leaf 4342087) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899473287231209766920) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4342089))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))) (.fork (.fork (leaf 4309323) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)))) (.fork (.fork (leaf 827006209981051255601953849414) (.fork (leaf 62129856716879) (leaf 4211023))) (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 44535523123217) (leaf 62128917192783))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 70926084087889)))) (.fork (.fork (.fork (leaf 50033618231379) (leaf 48934106603603)) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 53332555800661) (leaf 4342101)) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (.fork (leaf 53332690018391) (leaf 4211031))) (.fork (.fork (leaf 53332287348821) (leaf 48934106603545)) (.fork (leaf 53332287348809) (leaf 53332287348761)))) (.fork (.fork (leaf 48934106505241) (.fork (leaf 53332287332425) (leaf 53332287332377))) (.fork (.fork (leaf 48933972287513) (leaf 53332287234073)) (.fork (leaf 52233044189211) (leaf 67626072694811))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 53332555817045) (leaf 53332555767837))) (.fork (.fork (leaf 53332690034767) (leaf 69825498701915)) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (leaf 70927023611999))) (.fork (.fork (leaf 53332555735073) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (leaf 4358499))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 65427989127267))) (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 69826572574827) (leaf 62129856929871))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (.fork (leaf 62129856700463) (leaf 70927023743087)) (.fork (leaf 62129856946281) (leaf 62129856913489)))) (.fork (.fork (leaf 70926084186193) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227441) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (leaf 64329148555315)))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 64329148440629)) (.fork (leaf 64328208916533) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 69826975162455)) (.fork (leaf 69826975162423) (leaf 69826975031351))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 137996964552795))) (.fork (.fork (leaf 4268551) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926084087873)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (leaf 4538757))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4473223) (leaf 110510650499207))) (.fork (.fork (leaf 110510650499205) (leaf 110512261177481)) (.fork (leaf 114912455172233) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 96217938927759))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 4456847) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (leaf 4456849))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4571537) (leaf 85222151577731))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 117110136283269) (leaf 1000319631452539333066965942292)) (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 86322065875085))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 105014032031887))) (.fork (.fork (leaf 124805644050563) (leaf 124806046703747)) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (.fork (leaf 1039938548413022026771641434148) (leaf 4424101)) (.fork (leaf 100617059360903) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 130303739076653))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 4407727) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766673)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4473269) (leaf 1084509830141125496230477217846)))) (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 106115288719541))) (.fork (.fork (leaf 136901614297269) (leaf 136902151184567)) (.fork (leaf 136902151184565) (leaf 141303955857593))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 106115557138605) (leaf 139101174472877))) (.fork (.fork (leaf 139100905971885) (leaf 106115691405487)) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 117111478853765) (leaf 117111747289221))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912724066501) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 114912858284231) (leaf 119311441666247)))) (.fork (.fork (leaf 119310502109321) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904835801289) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (leaf 4506059))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (leaf 4538829)))) (.fork (.fork (leaf 4587981) (.fork (leaf 114912858316945) (leaf 114912724066449))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4407763)) (.fork (leaf 4522451) (leaf 1158785629363652716748094996564))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034913876) (leaf 4473301))) (.fork (.fork (leaf 136905775325399) (leaf 136903762043093)) (.fork (leaf 136903762043081) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 139103053717661) (leaf 139103053652125))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 4588005) (.fork (leaf 136904835899593) (leaf 138004750229731))) (.fork (.fork (leaf 138004481728715) (leaf 130307900154029)) (.fork (leaf 130307497500845) (leaf 139104127393965))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 139104933028083) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 141304224751861)) (.fork (leaf 136905775538359) (leaf 136905775440087))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 141303956283609) (leaf 136905641238713))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641107641) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4588025) (leaf 139105067163771))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105066770555) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (.fork (leaf 4555261) (leaf 4432411)) (.fork (leaf 141304224751809) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1171471) (leaf 1220629))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2105473))) (.fork (.fork (leaf 137998441078801) (leaf 138000856997941)) (.fork (leaf 138000991215671) (leaf 9663807499))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 12080021515)) (.fork (leaf 12214255627) (leaf 12885426187)))) (.fork (.fork (leaf 12886040640) (.fork (leaf 13422362635) (leaf 13690830859))) (.fork (.fork (leaf 14228217940) (leaf 9866182672)) (.fork (leaf 83572547584016) (leaf 9663963152))))) :=
  ⟨⟨⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 31 0 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 41 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 138548129792016) (leaf 10201751576))) (.fork (.fork (leaf 1204259) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526))))) :=
  ⟨⟨⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13422977096))) (.fork (.fork (leaf 13691412556) (leaf 14228283476)) (.fork (leaf 14362501206) (leaf 16912638076)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 105563317338136) (leaf 10201096216))))) :=
  ⟨⟨⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩,⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 138548666662936) (leaf 12080021539)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 13422362659)) (.fork (leaf 13690830883) (leaf 14228414548))))) :=
  ⟨⟨⟨(jointC h 11 0 32 1 (by decide)),⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩,⟨(jointC h 11 0 61 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 26 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912769148) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (.fork (leaf 116559910174766) (leaf 105565196386356)) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 138550545711156) (leaf 105565330604086))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 116560447045686) (leaf 109964048269376))))) :=
  ⟨⟨⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112163071557696) (.fork (leaf 116561118134336) (leaf 138551351017536))) (.fork (.fork (leaf 13690830915) (leaf 112163608428616)) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (.fork (leaf 138551887888456) (leaf 116561923440716)) (.fork (leaf 117661435084876) (leaf 138552156323916))) (.fork (.fork (leaf 138552693194836) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2301963))))) :=
  ⟨⟨⟨(jointC h 31 0 37 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 37 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2629643))) (.fork (.fork (leaf 2695179) (leaf 2891787)) (.fork (leaf 3022859) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (.fork (leaf 3678219) (leaf 3678347))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 18858770448) (leaf 19932512272))))) :=
  ⟨⟨⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335165456) (.fork (leaf 20737818640) (leaf 20872036368))) (.fork (.fork (leaf 21543125008) (leaf 22885302288)) (.fork (leaf 23690608656) (leaf 24764350480)))) (.fork (.fork (.fork (leaf 25703874576) (leaf 30133059600)) (.fork (leaf 30938365968) (leaf 33891155984))) (.fork (.fork (leaf 34159591440) (leaf 2302099)) (.fork (leaf 2433171) (leaf 2531475))))) :=
  ⟨⟨⟨(endpointC h 7 0 22 0 (by decide)),⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 41 0 (by decide))⟩,⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2547859) (.fork (leaf 2629779) (leaf 2810003))) (.fork (.fork (leaf 2891923) (leaf 3022995)) (.fork (leaf 3137683) (leaf 3285139)))) (.fork (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355))) (.fork (.fork (leaf 3842195) (leaf 4137107)) (.fork (leaf 4169875) (leaf 18321965080))))) :=
  ⟨⟨⟨(endpointC h 8 1 26 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 42 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩,⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932577816) (.fork (leaf 20335231000) (leaf 20737884184))) (.fork (.fork (leaf 21543190552) (leaf 22482714648)) (.fork (leaf 23690674200) (leaf 24764416024)))) (.fork (.fork (.fork (leaf 25703940120) (leaf 26911899672)) (.fork (leaf 29327818776) (leaf 30133125144))) (.fork (.fork (leaf 30669996056) (leaf 30938431512)) (.fork (leaf 31475302424) (leaf 33891221528))))) :=
  ⟨⟨⟨(endpointC h 11 0 19 0 (by decide)),⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩,⟨(endpointC h 11 0 47 0 (by decide)),(endpointC h 11 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 62 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩,⟨(endpointC h 11 0 25 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩,⟨(endpointC h 11 0 41 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34159656984) (.fork (leaf 2236451) (leaf 2301987))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (leaf 2695203)))) (.fork (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3285027))) (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3678243) (leaf 3678371))))) :=
  ⟨⟨⟨(endpointC h 11 0 61 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 18322145326))) (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 24764596270)))) (.fork (.fork (.fork (leaf 26912079918) (leaf 30133305390)) (.fork (leaf 30938611758) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 22080290868) (leaf 23690903604))))) :=
  ⟨⟨⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764645428) (.fork (leaf 26912129076) (leaf 30133354548))) (.fork (.fork (leaf 30938660916) (leaf 34159886388)) (.fork (leaf 18322210870) (leaf 18859081782)))) (.fork (.fork (leaf 19932823606) (.fork (leaf 21543436342) (leaf 22080307254))) (.fork (.fork (leaf 23690919990) (leaf 24764661814)) (.fork (leaf 26912145462) (leaf 30133370934))))) :=
  ⟨⟨⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938677302) (.fork (leaf 34159902774) (leaf 17516986432))) (.fork (.fork (leaf 18322292800) (leaf 19932905536)) (.fork (leaf 21543518272) (leaf 22080389184)))) (.fork (.fork (.fork (leaf 22483042368) (leaf 23691001920)) (.fork (leaf 24764743744) (leaf 26912227392))) (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 30938759232) (leaf 2236483))))) :=
  ⟨⟨⟨(endpointC h 26 0 37 1 (by decide)),⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2433219))) (.fork (.fork (leaf 2629699) (leaf 2695235)) (.fork (leaf 2744387) (leaf 2891843)))) (.fork (.fork (leaf 3022915) (.fork (leaf 3285187) (leaf 3678275))) (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (leaf 18322358344))))) :=
  ⟨⟨⟨(endpointC h 32 0 11 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932971080) (.fork (leaf 20738277448) (leaf 21543583816))) (.fork (.fork (leaf 22080454728) (leaf 23691067464)) (.fork (leaf 24764809288) (leaf 26912292936)))) (.fork (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33891614792) (leaf 34160050248))) (.fork (.fork (leaf 18322391116) (leaf 18859262028)) (.fork (leaf 19933003852) (leaf 20872527948))))) :=
  ⟨⟨⟨(endpointC h 35 0 19 0 (by decide)),⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 11 0 (by decide))⟩,⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543616588) (.fork (leaf 23691100236) (leaf 24764842060))) (.fork (.fork (leaf 25704366156) (leaf 30133551180)) (.fork (leaf 33891647564) (leaf 34160083020)))) (.fork (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 26912391252) (leaf 30133616724))))) :=
  ⟨⟨⟨(endpointC h 37 0 31 0 (by decide)),⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 62 0 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938923092) (.fork (leaf 18322473046) (leaf 19933085782))) (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 30938939478) (leaf 18322784380)))) (.fork (.fork (.fork (leaf 19933397116) (leaf 21544009852)) (.fork (leaf 22483533948) (leaf 23691493500))) (.fork (.fork (leaf 24765235324) (leaf 26912718972)) (.fork (leaf 30670815356) (leaf 30939250812))))) :=
  ⟨⟨⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))))) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 8246941245443) (leaf 21441080778755))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 14844413698051))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 43433863553039))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4210959)))) (.fork (.fork (.fork (leaf 79716807745551) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229))))) (.fork (.fork (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 4243733))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 13745439023113))) (.fork (.fork (leaf 18143619768329) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214231765019))) (.fork (.fork (leaf 85218258296859) (leaf 85216110829595)) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 18144022454287)) (.fork (leaf 52231030431771) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53330676293663) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 30239724216359) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 57728185999399))) (.fork (.fork (leaf 57727112241161) (leaf 57728185999369)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289)))))) (.fork (.fork (.fork (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 58827026571307))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95115071037483)))) (.fork (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))))) (.fork (.fork (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 61026049777679) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4358447) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4325683))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))))) (.fork (.fork (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4243765))) (.fork (.fork (leaf 4358453) (leaf 34638307680279)) (.fork (leaf 30239992635415) (leaf 65424633258023)))) (.fork (.fork (.fork (leaf 65424633258007) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 4210999)) (.fork (leaf 31339772813353) (leaf 31339772813337)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 31339772715033))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (leaf 35737953443865)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 35738222026797))) (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 33538661785629))))) (.fork (.fork (.fork (leaf 35738356244527) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216705591)))) (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 46734143692805)) (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420))))) (.fork (.fork (.fork (leaf 48933972287557) (.fork (leaf 4243781) (leaf 47834058006599))) (.fork (.fork (leaf 43435608825863) (leaf 807196751205662003570263212038)) (.fork (leaf 4342087) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899473287231209766920) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))) (.fork (.fork (leaf 4309323) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)))) (.fork (.fork (leaf 827006209981051255601953849414) (.fork (leaf 62129856716879) (leaf 4211023))) (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 44535523123217) (leaf 62128917192783))))) (.fork (.fork (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 62128917192777))) (.fork (.fork (leaf 53331750363153) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 70926084087889)))) (.fork (.fork (.fork (leaf 50033618231379) (leaf 48934106603603)) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 53332555800661) (leaf 4342101)) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))))))) (.fork (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522710) (.fork (leaf 53332690018391) (leaf 4211031))) (.fork (.fork (leaf 53332287348821) (leaf 48934106603545)) (.fork (leaf 53332287348809) (leaf 53332287348761)))) (.fork (.fork (leaf 48934106505241) (.fork (leaf 53332287332425) (leaf 53332287332377))) (.fork (.fork (leaf 48933972287513) (leaf 53332287234073)) (.fork (leaf 52233044189211) (leaf 67626072694811))))) (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 53332555817045) (leaf 53332555767837))) (.fork (.fork (leaf 53332690034767) (leaf 69825498701915)) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (leaf 70927023611999))) (.fork (.fork (leaf 53332555735073) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 65427989127267))) (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 69826572574827) (leaf 62129856929871)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (.fork (leaf 62129856700463) (leaf 70927023743087)) (.fork (leaf 62129856946281) (leaf 62129856913489)))) (.fork (.fork (leaf 70926084186193) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 4227441) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (leaf 64329148555315)))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 64329148440629)) (.fork (leaf 64328208916533) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 69826975162455)) (.fork (leaf 69826975162423) (leaf 69826975031351)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 137996964552795))) (.fork (.fork (leaf 4268551) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926084087873)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (leaf 4538757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4473223) (leaf 110510650499207))) (.fork (.fork (leaf 110510650499205) (leaf 110512261177481)) (.fork (leaf 114912455172233) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 4456847) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (leaf 4456849))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4571537) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 117110136283269) (leaf 1000319631452539333066965942292)) (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 105014032031887))) (.fork (.fork (leaf 124805644050563) (leaf 124806046703747)) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (.fork (leaf 1039938548413022026771641434148) (leaf 4424101)) (.fork (leaf 100617059360903) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 130303739076653))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 4407727) (.fork (leaf 97318524526761) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766673)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))) (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4473269) (leaf 1084509830141125496230477217846)))) (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 106115288719541))) (.fork (.fork (leaf 136901614297269) (leaf 136902151184567)) (.fork (leaf 136902151184565) (leaf 141303955857593)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 106115557138605) (leaf 139101174472877))) (.fork (.fork (leaf 139100905971885) (leaf 106115691405487)) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 117111478853765) (leaf 117111747289221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724066501) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 114912858284231) (leaf 119311441666247)))) (.fork (.fork (leaf 119310502109321) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 136904835801289) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (leaf 4506059))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))))) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (leaf 4538829)))) (.fork (.fork (leaf 4587981) (.fork (leaf 114912858316945) (leaf 114912724066449))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4407763)) (.fork (leaf 4522451) (leaf 1158785629363652716748094996564))))) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034913876) (leaf 4473301))) (.fork (.fork (leaf 136905775325399) (leaf 136903762043093)) (.fork (leaf 136903762043081) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 139103053717661) (leaf 139103053652125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)))) (.fork (.fork (leaf 4588005) (.fork (leaf 136904835899593) (leaf 138004750229731))) (.fork (.fork (leaf 138004481728715) (leaf 130307900154029)) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 139104933028083) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 141304224751861)) (.fork (leaf 136905775538359) (leaf 136905775440087))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 141303956283609) (leaf 136905641238713)))))) (.fork (.fork (.fork (.fork (leaf 136905641107641) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4588025) (leaf 139105067163771))))) (.fork (.fork (.fork (leaf 139105066770555) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (.fork (leaf 4555261) (leaf 4432411)) (.fork (leaf 141304224751809) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1171471) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1876069)) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2105473))) (.fork (.fork (leaf 137998441078801) (leaf 138000856997941)) (.fork (leaf 138000991215671) (leaf 9663807499)))))) (.fork (.fork (.fork (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 12080021515)) (.fork (leaf 12214255627) (leaf 12885426187)))) (.fork (.fork (leaf 12886040640) (.fork (leaf 13422362635) (leaf 13690830859))) (.fork (.fork (leaf 14228217940) (leaf 9866182672)) (.fork (leaf 83572547584016) (leaf 9663963152))))) (.fork (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 138548129792016) (leaf 10201751576))) (.fork (.fork (leaf 1204259) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13422977096))) (.fork (.fork (leaf 13691412556) (leaf 14228283476)) (.fork (leaf 14362501206) (leaf 16912638076)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 105563317338136) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 138548666662936) (leaf 12080021539)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 13422362659)) (.fork (leaf 13690830883) (leaf 14228414548)))))) (.fork (.fork (.fork (.fork (leaf 16912769148) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (.fork (leaf 116559910174766) (leaf 105565196386356)) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 138550545711156) (leaf 105565330604086))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 116560447045686) (leaf 109964048269376))))) (.fork (.fork (.fork (leaf 112163071557696) (.fork (leaf 116561118134336) (leaf 138551351017536))) (.fork (.fork (leaf 13690830915) (leaf 112163608428616)) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (.fork (leaf 138551887888456) (leaf 116561923440716)) (.fork (leaf 117661435084876) (leaf 138552156323916))) (.fork (.fork (leaf 138552693194836) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2301963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2629643))) (.fork (.fork (leaf 2695179) (leaf 2891787)) (.fork (leaf 3022859) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (.fork (leaf 3678219) (leaf 3678347))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 18858770448) (leaf 19932512272))))) (.fork (.fork (.fork (leaf 20335165456) (.fork (leaf 20737818640) (leaf 20872036368))) (.fork (.fork (leaf 21543125008) (leaf 22885302288)) (.fork (leaf 23690608656) (leaf 24764350480)))) (.fork (.fork (.fork (leaf 25703874576) (leaf 30133059600)) (.fork (leaf 30938365968) (leaf 33891155984))) (.fork (.fork (leaf 34159591440) (leaf 2302099)) (.fork (leaf 2433171) (leaf 2531475)))))) (.fork (.fork (.fork (.fork (leaf 2547859) (.fork (leaf 2629779) (leaf 2810003))) (.fork (.fork (leaf 2891923) (leaf 3022995)) (.fork (leaf 3137683) (leaf 3285139)))) (.fork (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355))) (.fork (.fork (leaf 3842195) (leaf 4137107)) (.fork (leaf 4169875) (leaf 18321965080))))) (.fork (.fork (.fork (leaf 19932577816) (.fork (leaf 20335231000) (leaf 20737884184))) (.fork (.fork (leaf 21543190552) (leaf 22482714648)) (.fork (leaf 23690674200) (leaf 24764416024)))) (.fork (.fork (.fork (leaf 25703940120) (leaf 26911899672)) (.fork (leaf 29327818776) (leaf 30133125144))) (.fork (.fork (leaf 30669996056) (leaf 30938431512)) (.fork (leaf 31475302424) (leaf 33891221528)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34159656984) (.fork (leaf 2236451) (leaf 2301987))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (leaf 2695203)))) (.fork (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3285027))) (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3678243) (leaf 3678371))))) (.fork (.fork (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 18322145326))) (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 24764596270)))) (.fork (.fork (.fork (leaf 26912079918) (leaf 30133305390)) (.fork (leaf 30938611758) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 22080290868) (leaf 23690903604)))))) (.fork (.fork (.fork (.fork (leaf 24764645428) (.fork (leaf 26912129076) (leaf 30133354548))) (.fork (.fork (leaf 30938660916) (leaf 34159886388)) (.fork (leaf 18322210870) (leaf 18859081782)))) (.fork (.fork (leaf 19932823606) (.fork (leaf 21543436342) (leaf 22080307254))) (.fork (.fork (leaf 23690919990) (leaf 24764661814)) (.fork (leaf 26912145462) (leaf 30133370934))))) (.fork (.fork (.fork (leaf 30938677302) (.fork (leaf 34159902774) (leaf 17516986432))) (.fork (.fork (leaf 18322292800) (leaf 19932905536)) (.fork (leaf 21543518272) (leaf 22080389184)))) (.fork (.fork (.fork (leaf 22483042368) (leaf 23691001920)) (.fork (leaf 24764743744) (leaf 26912227392))) (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 30938759232) (leaf 2236483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2433219))) (.fork (.fork (leaf 2629699) (leaf 2695235)) (.fork (leaf 2744387) (leaf 2891843)))) (.fork (.fork (leaf 3022915) (.fork (leaf 3285187) (leaf 3678275))) (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (leaf 18322358344))))) (.fork (.fork (.fork (leaf 19932971080) (.fork (leaf 20738277448) (leaf 21543583816))) (.fork (.fork (leaf 22080454728) (leaf 23691067464)) (.fork (leaf 24764809288) (leaf 26912292936)))) (.fork (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33891614792) (leaf 34160050248))) (.fork (.fork (leaf 18322391116) (leaf 18859262028)) (.fork (leaf 19933003852) (leaf 20872527948)))))) (.fork (.fork (.fork (.fork (leaf 21543616588) (.fork (leaf 23691100236) (leaf 24764842060))) (.fork (.fork (leaf 25704366156) (leaf 30133551180)) (.fork (leaf 33891647564) (leaf 34160083020)))) (.fork (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 26912391252) (leaf 30133616724))))) (.fork (.fork (.fork (leaf 30938923092) (.fork (leaf 18322473046) (leaf 19933085782))) (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 30938939478) (leaf 18322784380)))) (.fork (.fork (.fork (leaf 19933397116) (leaf 21544009852)) (.fork (leaf 22483533948) (leaf 23691493500))) (.fork (.fork (leaf 24765235324) (leaf 26912718972)) (.fork (leaf 30670815356) (leaf 30939250812)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [2416720113589386319141960028175,244597423605448176702958263867608043541,22717804197570936019325552790081564,2795589178279578608743152335584827031729545696354209435680,180786690887057399296261342489443831842,4536095224758256227553485590563,32886730854116157514563312765433374896712696565799,25151990491887668129870123727786025,334986226631124635566015799560618381354,204715716399240931661029344854877540396,180781498580256658232740009300354928687,43567269502090665129625028923592753,200727545178490136053102600837239607479,37930991825226651537611,196739373710084838569004015051107209445,244597423595527730689204753130610757863,22717804196366732980586532435136745,180786691055417244786286724495748370667,233962301555033768375663631139632320750,3169205089899514502266808701167,334986226631124635566015735788138664176,204715715240452891677689824394535899377,145237709042,110339657972,3644650234838908657026756776181,337644439194149424428049649083057311992,3644650234838908665822849798393,337644682622678749505226878858565652732,24989711405599679413259709092335870,147387617535,26449559607646075569163022626820354,149531234563,129667010820,146314006789,139865002246,29856826167367962444069992996016391,3644632100508856551023087980808,310730685032267724477960457,26854801702185222375792807223038219,232140323415797669238149389,233962301564917945434128989302559871246,212692057929625910616795628322530791696,233962301564954213651349200758264303889,196739374274607258476056057037340283169,25962752021863400093065534578921764,212692057335377215059369014069516308775,24015492156778941549673108508283177,36348613611995264012430942070116662,1860309398045626175760851655693003421936571696131947705446429720470669875751260499,24015492156778941693797094019338580,196739374185455023761037313553412002136,24016036828635119678110564402598234,265862232723678548598829126245079847260,20528264717921630841987060077302114,265862476172014914599720371987679810001,745358899820014609241247434488274087610703334395908567,186104252075671479867369263687937561048,43162096766047774152942870219264473,2896553964591018391556215411051490582794714,24989711368122979023220606944547292,186104251986539797038821883895201075677,745358899820041842464749624122198056161171201282314718,168167545173303350404452618177898385892,751328401830199965595201289394025873053751355124290021,4660951431707767408841036249135534606768111568472548164038920219918557204433060065956485820862925042375299583]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 587239501818252747170684524054261462624660883202297964647929474398735029902532379383411354205729006262071811213580950404500827211056637809441877921087370890997864571427029312714408345109894853233661627336311116342714369398496646045209980360528023599169484300937135154155372435799533832742300302136991588883844945285696358616762435306790537256119851434298024021219104738509212891376723789436319455930396947248874336299479153230137438724938064992451840784689867660025581575751273336995150077782415418959441740956217582697755595475300166030983640703063970787215914378718312438986856908435342807452601670566768462374304368481177092376403330009677027094376935391896459237769928860996272039446341209835545030929153778523919815138197350961571323997581956098527735410968705864193795037484126389520804501985810651587119052615220502495327329337390962608463286367083188097366489791715311726626984493637335856061607289143005332616482728473398487311042372891124969067107324380476560820887798064195010040344947050071205309400245925673212588877603692620651604357692733945971345105656103173002331074263919058034352486873399973885047809754845451948156344671745110725691753852409151837911305335453317767754158434220729688821868503093104921900920963529594931110148965143175839129883796133505757924944654829091435330957914217992957897696513163623390752271438668230621451589266660286866444599227319992901791022501527635716270294194202308444557586920045347810207053273889209898093419509204551173900617867195702968616271206431666162198201825268607418231216960329178262126257458041986119642932192252450220979181366187693592634088600756536637070215081318733565452142296953944995412423545823889352144941719176992345373372191423726774443268245224466778332695069381581962165768759067071500118188708951631660524606505945882453485814492526072635212679418427425929562440139643021278034121159187281642692560764795432062192089065559145696981835660289887804434735873622676914101074882613480045622115116897294093537822884055331552270429589761271667507374517339967578489880652452728845121084105656670728919068079713081938112879015164280163747199700331211088188279532909117540045040431110177024394972099485909028842077822028916735098589539393872447716373943267078369887951442143230765564190407492947922877852182762937424125062055006949002302059326574581007507411543787429960438817885117029828127773803471868605143600269695439031497592657311497163506705086423638383758729373911051632647395910990201937756758793987685210818802643873129150907377232750986689923882770483718672972243082225380991183927401995492580496822448437413886761703521320894154670028057806136310496351295544657146273404575701198006021646150430755919855388890407146275645329599671966240904088144031988184996915518517112941111704500099263342392774984598357123777599119577125600836122589953005638971561377546307991666331464080438467759514701278049731900169138098241025655713492458040913576425391587508025479182423721265864622442866827257883659723861401904608371851912455221744248719993502196642030633014126719181022699861902844383770087053456489042403225262260447670423344930123880782770816905446033934)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43242750948432238402841872903017047,289792231345834419250932274953537065575,212690516010896621932307325074059301490,2911758290802637286683556647542,1644360048722908113337516836491368159711863,1408686132440504643367843137582360346667255744609496149407152174545348564882165826161587201317704597409984269077625065811274146878073,148459852410,171958756401406623439559965915246765855022735061696742773518384860240183951524049239463301139427163954084452723434635074560168572,25962603507745050016945417319125630,311059879228909325849004238567654429311,122047429718497046194311240301905140033911867413130,32453915510862602248077773164221068,42594189297145527381072347183256206,60728577971631939707878150100545862369560184936444502574714213381645302814826974473697261704452640173140301943441,60728577971631939707878146618493968620812142660761705713149115898524359017911946305956480559738225193780869436050,6204287331346666654518686071043287980762753540412666548888,685879352870119953820046191224656377792988076494776857537881343210306226207111923391775054473038426136457262978405024,206045106198739534249954757431967027877,41945152189828673927506035142103718,136922816360386240530227811581835023015,3268289863133308068728265839272,676028851321021334016976431199620474341718141677160495870894269859244795764237620738921487909317197226255605980828330,156866754083247740392089544685880349357,24502874109260193320881697697501871,1677031144361274233484794897576251079398064,180786690877146625427060612515202601650,206045106109543777467506061348937241272,25962752096817538833002882751959739,42837340469862738669863241236419264,43486615319706200879726026239840962,674797538627384006542393759303367268010589130521940167451441782048120565130619261771436105635523623269666507171402437,679722789401933316443928639315885219736224097930748348284935318723651280352056413097862888917384237724767335670190790,43812262964150707576747827131454151,138791064266,138791326411,138792374988,138790015693,138790802126,138791981775,138792112848,138793685713,41944676733798531495709248820712146,41944914447302065171209562179834579,139863954133,139865526998,42269195287456958222492404841288407,145238627032,145238889177,666178349771922714213906671174584570890448206859544134203907196508183365321363318086067921345595968316053948983251674,666178349771922714214707719281460852490727937556525850992828092865941813493104246950189234892267547973240057298522843,146312368860,146312434397,140938351326,140939399903,142011306720,142012093153,142013141730,142014452451,42918232394773811676058716882440932,143087669989,143085310694,143086883559,143085048552,143086818025,143087276778,43242988661935772078342186262139627,144159052524,144158790381,144159576814,144160363247,147385389808,147386438385,147386045170,147384341237,148457951990,148459786999,148459918072,680954102095570643918511311212138426067353109085968676704387806534775510985674772065348271191177811681356434479616761,44867086978116139380684467528078074,149533659900,150607008509,150605435646,42269848960903835281478738002481919,127616597381139409817474135336864092928,44542112777886345611356556604084993,45191149885203199064922868645237506,44542132587345121000604190248211203,44461220852975272587126889360790276,43812342201985809133755960339600133,19148456740462739700920832449975046,45435014256477161523720047385776903,25963197756440607443559670334100232,60728577971631939707747776316008561511290962136703505510841821921329739097871233317197800156553371644585132004105,37159692081219635016118158491751178,4700814522360816914288995351122489271578295023060015998412009906663191374060802823748123935568182601974860354936551609099,2931508511770125558515583161100,2931578632419250345192301826829,29857420399139886651724736125899534,3169281252668908119266956415759,3169281252668872081673844429584,4437086614293784211702045217553,4437086614293820249297304687379,3644650234838872628229737812756,4516285764802221305012859179797,4516285765982939033117443494678,4516285765982939033116906623767,29856974740725743914825768683082520,3307908778618033211142551573273,3307908780684086572792720855834,2733473164185317259833700913947,2931567749578026538715247285020,2931509719957967308410813944605,3248480404358026903089242706718,3248480404358026903088705835807,4516285765982812925730270483232,4516285765982939033117445460769,4516266421989107470946063880994,215350837716757361802056450171237143331,4437086614293820240499064181540,4437086614293820249297305211685,4437086614293820249295157203750,3169281252668908119269104423719,3644650234838908665829293298472,3644650234838908665829292249897,3307908780684086572791647114026,3307908780684086572792722690859,2931567749577900431328611144492,2931567749578026538715785073453,2931567749578026538715784155950,2931567748397308810611199841071,3248480403177309174984658391856,29856826167367962444069992995918641,24014927634359034497631122274652978,28559851265248772635984480359682867,25962603507745050016945417319617332,3644649025913053013600563106613,36348613611995264012428742509990710,24015492156778941549673108507726647,36348613544294680262278551577203512,24015403004544226530929624579445561,24015492193046716318264766279848762,29858083935000943687647064321692475,25962752096817538851015082238055228,171958756401406621635879235468005940702251109977447895822402238436567484162396912175758005437318765208380479284092661354840822589,171958756401418937468777087512520758115347247960773830546129515192649847355310092506029468213567374441176458500631604713832420159,4549711394572603867728902718383357571207631681,26611551472501989533895802172478274,354244615838900883189965544579389297476,2896650335649181557428597256690425469670213,28559851372847745428279746837877575,305741587804228498985678562294759822152,36347989610424589072672802137445196,27098557114181036642074973939635021,5527941436435529781595289909910107469299529752007141764235284361621908986250650188817374283111994377708315081604841182031,354247131342993247830427383323773178705,29856974723800339718400574065513299,233962301564917944548451073376853660500,305740289611161949215212099532488086358,168165110917787155334188282055131665250,244591987919657472651178308204752180067,212690516020836410021178806148493480804,212690516020761455292052988652118086501,4437086614293784194105561027430,5538028350021806768268985469687038009219197514563092434281735193724591861192801324507496575472822120118250072843669836647,2880193821469335973430541766318724724396904,233962301564954213651349218352329397097,1377628525841276796679312010525527233008493,28559851377683448706725066174370670,334986226631124637632339372797094269809,28559851265248772599960081387230067,334986226631124635565961729976810869620,11106778459664890910575025910906120530865951612,119642852593410636267825210153010729857,204715715834672574343773432228915319682,2599417775696536220268377192238943586345498836151864234883,24015403003335005581428613681812358,174443973988401363246565036099699655027577094983116954663274222471,6106084881283508794116259750761579975284114648218984780692,334986226631124635566015755579347964821,337644682622694467902191211262225814423,37159860451945310204367207345001370,11280538137644487117459915507465246349910508161107757503387,233962301564954213651331188558778078110,36997581374121130480728698708562847,11106990825108841073412397607028477404172260258,5787373705115954696724124158258484712745684104637124973480,212690516010896621932289288684243522473,1882541480946132309873896568056504978684246386055237635346289104809423364111766507,372204042546194121397460360335843202029,233962301564937288689946671139265156078,32453905642403350847595833979311087,1749126375962216160390997797760525440298183048745350703775121969061324117200344062,674797538664084470723078153199393851611387172671285671008729531711228781186647676267419437164279561853007588000633855]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 139602234283017318444028188367135227754237386251092139450569745816233405775880684160711930146048421804111789945779069025227075329341606822278777932495293039191347800487527429077713481392309910248218439341629372383621217735420204945696686385441933492691096114747072385479335181728321401512406863879296402490015374210005179191838168758890812364774593720900970180183109042055417262661209347528224055950558503431879156320319737887013093383877458140330310904390837888994206519543642739738699183484406517626180057711230008205148489510487844784106504592112912262087451044001684160296043476896836645325004865307322056031074704340566042940189316807348030836044918814903791685818017619195279845933678872352596427895557406023574761200668716716243423055650687194921961928232463649213719488613590785489875447548621976975798888763119521541543022973419831828819988416477661474593768408569305479680467842522115674637412186445383743009217728679204878791765189827475842739394367731961839372810199989609984894555184906840353605808414757022804575205643297447039286517697815297267056158874582143843709988464188341841916064139410476166898741013838044216450178755690768035777899118939567371486626036864193352908968158219902520805533810271177383485622427890250652850094595399521772068175262585250220447967299207320135168127880475110649365776004343482632051596385331642386363363757031829576433560272957268361763070316383826706776322765557349277355855458119081180350389853754657631506199320100536543964066359948503523730966374502918330561384561117723709172464727297479369350157367632709813529633464617009432571312302638537638116076828133536813301991031830216030568355548900615955258423126397454396730150219027794764014814951066148311879880321094590571527797434563846137953017868680206155579079401811838562349998278162786089255013907513251151809639368943485183478642800681575653733273447530155141393382808594937982003408952968913769842936925884601903854206568755337747165969124725445527192410060979913547148387877168303026521136386881166030911112682641340512185118359973935486003509685705666172217185248117388295436615334449730065241574266821368631844657578947191843856835959864389482513726495948990868854951497377976944620258307740618690851663444916031653651499456506409680602273913911521815263700506990953366178650785699838900967305591692996040059583226093430908416417612572531433541599329159082636329464052133684305241072954007420862806852914600563619027693756238890757702158427555584888061847898100126644762526814458553330898709955649335993987147644576058799307182568223227364189290046272682821136975271205750816477836304658257357375726657882858626081768896311861360039660626418178277798004650251374159069662512233463042050023259528837288791913928601428562689034972995257394833058195947414298083079860467479090294904638809555136048236196974161528025921230611332575950288491226399310181382264166056619429607275716944584016707658549502171984758100931227941005377329475226424327053726800993341692920251526254795140409067134900978467823362651633723285273224517340350134269279994155436698211688757085803003308633100837778218516876532839434206766701181603402199370626500951657172739790108065248136302742631646215649159367628410839441796963772431367867925519518908305738770236570659879862312396193218931088504193154529732543049190946821499769770013521590499924069494975186254157843645992756950148144080972831129515885297063691795308257496842094310347037130031445495516984013197181208837845878476220641435619251415254761051450778756866668200568009214896270363438332544868331393348391214137059165480878248549999011752486285089958568046633320122687721427931339281308044986782954103344498447673334871031704635681241533777203972746656670730871126241183344)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [305742966938750860027394045231904462023,1481023850745019875295676635358312045745503,180786690887019922300633359198328100193,29856974740725743986881163159967076,24014927634359181999515117696554342,41216362206313673940457628393936290,7405832655303098032860191661279645585153106096633852204471,7171852665026073365665195712529478176565888393052274446602071262172602,353595011675925481313622101479824364987,4660951431708301625631731700721401690271459082463520019892483030657097136984267997448110562152036928663426492,40891873363221060705815666282468802,305741587804222453913786439643521488332,2931567749430452586125570872782,24015403004543931401038843735184847,38182514128554406917175151563654569448008311021188048676120938661873430079957758582821629212031610245142781466068,27499321144600085936761563770385450328677141546290995085170189263473579507,312791155741117701465498874202033854269861464180703509304833306341561437869993969153579669996733015980747202660242936,4035144710689222472207563727741052170177627632481569969409109206985044199536603615838899442969628789858287677461854524927]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 10639605087472176085558061266210961832516819218144427978059215495208099533033872326684414614068337988481358008713411754697418935089009416358427682714750164099588186405543590889932041253862313485671851948132307464092845607870760794542008486653473534586591121286667026527846673851321009498054549731574520985912158529772213218780464873001379393269044000878792195377356983446446987113827824356120171729113454565777426373681079130648206858747539460907745480927814340456298937715209985867555020059037065495247191030811746779121409555445959931246745814227348981218678733545898492463452602496498437853132046050770709792374925965574885495134493228380863874102383039682445176148291692998027727822427200830964401091861174901852345219775084226090051982339344166064452390892719243816946002432216517378937925645736121774410833698947495607381936160658589526858559975755065413735002218676123965370162845471842641972387117663524313789060687717552444291476596048222810064454147889630292675048860701110558184596032123247844924764467708616743786221961597158308893921189184893405799814566561958430438622033879528335929629334132762595179767047134211767106508898210086101825380352476413911741526279896695282476919527463438129274376666552780503429606776725036074528318114010439195877642130804980200102414244212548584998013793064969624728246597385161808111445141810539692893489791105599556388065681628442249063546840771833627754848985826485223693214830544025903790900925979721424299821431165374441536776659317954208014269060219702727735247910956438153639560274915870987562378120902841474878651959686807670872023860191566515364515724109934150378350153813601763170179895308672990367401652644820713906792769947598111114349080716880591521486005621517913641394700121657053138954089713391493489305555598082850615115938311052119094605104536872056921478332935782068889063534324726451055132250956853904429215637262452186827601906071715431143277107654493227877946474983933450985179548332360891926490822691451194018266498262429349590899468469751809018235908623857091535525566896458317316316905656940905563572041221927186358560169606660429462564424369707805722660738500586110581625022917110062914137451387575372491465231394759958444337549537127341477718993142813070078200257200074990634841670273609645945199531326666140459960709942573713639076936066507794224691101958313544052954275802946042279360395329883961791380139476070161280693908746447554896979719526548982033368163976385187432701544923739460003801658500973721390509797537195662943078373343539978830182630065496263370271593563263629478917450014016837663447385467050304213120098917737006293838245377101018469654330869808092325671041095715045071430042451385792820651896587774727919278157866932740864120272563140118663858929178209773856924314281321140815775281866960349295381801481262923055239140)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36348613616830967308897256181634596,36348613616830967416983647238526502,36348613544294680244259755021211175,45191318289781158529746954191279657,37322139518890043049210806425490987,29856974723799896564157659196331565,2931567749430542671314674816558,36348613611995263976402144514283056,3248480403915305045320213468722,69453588600573953107259871565562574769143556454204523079433853121259166902350055998199788481227626035,204715715527663444600999124053932512821,41945340308347576014570147870250550,99064256055,19148842992262549350840910433326650,446096283949101959950210622,36429713539850698912568583945590337,26611551472501694385977413647636035,52093929536524157818439,138253991962742876746046859520825103945,171958756401418937919807378216421686831305924486228431931846675267546861382752193172328822679256729393274075525372565408631068234,19148843016445345784024781799429709,86177519182,11539956796951126501104641972487651351799448974986153095806031134505245281692420110663410073147336879571590732165411187936013887043901007,29856974723800044570495402229896784,28559851264039846780347651235780178,289791500574969112473386972039515608660,9024387452232821558911250618473614195940164889310489744985,29856974740725743914823576639247963,7258713083013303670230472422430194903333420135508447860318,128983942544662694295178733459481759675131256477283,26611551483382321910427464744834660,269408099157023010857464874322448136472502234062624358,334986226591504509679803576414528869992,334986226631124635565997741180838483563,36348583901434321181318742463747693,7405832655303098032862185503273322958962461807224272721518,2824648595313297358520123523674199400419266740110621494702347979367604252998735073043113863318525261158849404756172052083,24015403000916416018380011912566388,24014917728420868575359661779752565,198364101591735243564286210386396240728745591795641782816129973097256944556322137685393331921898045552078802314122515342376654958406202922618,354244615769565360657607717522465986172,2824648595313297358520123523674199400419266740110621494702347979367604253364110482375839592869446469337956188467174151805,24016086405474498940258565040117375,204317183291600500777199183033228347795729573201381479946988444276600421829082771768424181106831416187950336197371629324853622954227748935299,24014927634359181999515119844038277,25962752021862366931282223063635591,344805736732580243959976016073510668996492521986159850427532712325147003584486142868874648297176824353495546773739147,1377018814961397298710094143134070100016189727008233100,265862475865004573717246933364547753613,3644650234838872628229469378191,196739779833647096794409754901029820049,24014927625896258540359344638301843,353584951561122601090581810463697344149,269408099157033899893044085076450046244453651451057817,2824648595313297358520123523674199400419266740110621494702347979367604253364110482375174978871554011401468256140015015580,305741506674584039602324779197553579678,2824648595313297358520123523674199400419266740110621494702347979367604253364110482368528514284938045414707221795600176799,350936555684355638941192705867319154337,29856974740725743986942745207379619,36348613611995264102518327780742820,24015403004542750683297541253535398,24014927634358739277657348667315879,24014927634359919941346655232825000,354245183993957794326849152608494524074,180789044280397931634582743388680099500,24014897915335315691232747059418798,212690516020836410021178788556307437232,212690516010915964745421141548668556977,334986226631124637631780853866942961331,37321971167507476194809173950994101,2341309521597240974910751986740209737209527,351586159847331051444157930458828609208,353583896776796470836774495817057769146,23139521292806531960996851905939041488234633134986211284601634646979414040565637718461752883997774719007206939536194254509757,180786691055417244786286724494137726654,359053624936848659371366081,41468604950067456087750,233962301564917944991317048532981880520,2703702151933648721566110947017,24015403004542750683273349849847498,3238212052350653812332205630263897176579445064891991908503468277446156111050392595109344140240093504832563227349034833615,370973870077892906436747544704749048947677149938109105031860724177250192612754914686141129558792311051366555877697704796669187797,25962752021862366931282220647487191,29856964820279730161315023364265690,233962301555033768375591571344690517723,233962301555033768375573552548134524636,233962301555033768375573541551139198685,29856964820279139865504664390112990,29856964820280025435358374872520415,23139521292806531960996851905939041488234633134986211284601634646979414043560985457992242494875913509833368785945350486726377,2931567749135250637747737106154,40891843652660117082052339804411629,233962301555033768375699659921885271796,344805736732580243959976016073510668996492521986159850427532712325147003450681671676717353786987972533119645208647414,253903155390880393044860584262595712761,206045106109574001498440136028421134129,233962301564917944548451073376585029502,233962301564954213651421278132237014912,29857420400348812579478538015905665,22068687851210498055109441380161411,233962301564954213651187057966533351300,334986226591490000208748862462601467781,23139521292806531960996851905939041488234633134986211284601634646979414043558793071622877944786574807504104045054580284823430,233962301564954213651331188547771996039,196739779358268448826455222215275452296,233962301555033768375663628940072195977,36348613544294975410161736666748811,20991059131031081742661039485840568933380262448418932595508085746651304219042591818329834648110200831101132725108967450187662,116933333969600480352173641170382078465030152787857,27748455833809861944499745350948755,25962603507745050016945417319389076,119857585710319015125355296985217002404918193133461,244591987919657472651088113057506957206,29856964820279139541230102888585111,265862475835275876673440246468148991897,24015403025097441221909818387503003,212690516010915964745421159140854601640,354244615838900884223001227105633671081,334985658634503496242735626774791329709,69453588600573953107489614831295653448009664070174633896731732044875880220690705294600825687217641408,108524213413721979672592350405842613943800015460297,197406017147406284754602270478942246864,189061338186897393455686064729170890103080167041367392858019574066716665475529867651661988879166495334788334226858676245237505229552475019233,24544265226485810233769671935508679947869993086285308875581513336937526349938147067870770231836565659421649926784834496206841,5568342037677457761719977579212754934895479285866010153326495108391529642413800679384852571263670747077127155032575285242,2996158140860997623711959953069091509208447898336236505434919825140648216877855892533286300864696426254161299318883063804,3061200655156341463227930959539624819037544177202822880906882861096062219143631017197909848492112234127753364173337168669933779916799]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3569096977717530729142342984875725854280695763078827309683444946079262742819722379225239594728376422665387352183412073217970990485221651492918644252575989116301593504501741205028749350919437686830988595109451568627576021566111875802859989635664145180467152860891563404570893893281970189536250083613376236739095442740057342520308654954415937784040148289422622179758639543374271674897514148925687505544869919045857880145847629552196375460769552870554826514581318258110211507773182003052526084287261619945318508458910147694270392593106816394809560139332526000006289536045702111347267497016338515380545900000430791652596969346542777762802793594771766298177110480859844080509162509209701395415041665212668061443029352159943310640385534666114426182151419900095578106340400361762991970402594575393584107585794084905948546026747973266741342336314714548707701578387080918226710102943114367964991241197174609493703620787124697975019821633500905785342105953046545416213575507381307184274106345559168452068751289855400129694551973354844176135447955449118725679187279487901479559617037593101499365368057471698100427815613983442186859862004536806778880040615498128881166219134710151424589814121518508538733250472924410848105094332400200245044813188274116830950639244021122733215927673772333154499563996948919238949474690818169816155230486957297865558453869605200750110741610783513184952636986864190505292670906463120273195255323136306115845747554442606203403786310424792587390710668881996118924570531360792407135325322913561806845454562361082515498428883733588668541498894789352314056709669764335528647701039604129362868830752508458010982757286045345607116867861091990236846128234141070215866392419769905964023389111946778381717567811710964959881320533787518543277079213988509378512726577821649397337821866338268265655591746967929090225336421413605268350270217565882148391490275263804887770259493538528191615318475664846591719258221742890987905650240500663855176310032720029358631533868028590642178317137728825688060682195612052331615679012204566222886163670564305332844181507348429679795613174385742465145698311620891579948161867533766940426634076188513126229282380299867160646452618222660991971382141303333046393695819342086805482613010186010931803173931386583326395575105135517107784605364282332412625029510019258740376008448927145926408832059653371909355179999945434032645651502405614517227077596116973731569997171252154549106277531146971118211233800878961932862526646429226948689460151129649250790334106972692991196699330506922866571392485233921030762663156779502489444432860559502910663884504030264005584273709964005894095263341385437973161245108445748364209165045623533608120457847350066392589431389987599502013864663760792808380389381348273717121478120004476897006694425751753070162703562678800496972945663128364204996450090848006076508480294429643563020570419104510096117461242952519570106665056092465197021355979128525245698396205763710867541811099725433979481198430372999078917455954390123721551090399081003273313441293287316518731058105015192075136620290690241621893137451723543743630987378183051942828461395293936189256333757775447499937526796111869555630668587527138430192268533528129313757059502235543296908508538955577644101707509068942255686572775719557375749724038867596471649056904942573665270880512241225950079177201440392)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5568342037677457761719977579212754934166882107739656251913772025540846177928728616156929251519774971441340201386826110980,850780496270947030184693008998123726528879874283497432058440030214,305741587804222453913786512211288922121,83125069011206895827265674792395877354929721859015454648816835562017653072086220212464579244408997900576461264908,36348613616830967290882857672153102,359057019408000589192337425,5568289090780637728308663646972654529835931405020098381623263414067856605344663332483462491756996531324501068666915362910,44645758369276766894758860017160662042723626909575329452158070084672557609480698742902572315536553163316583831940,4516285765982884989921915050376,199140794345482287699605245233434311203093951682955,359054658098656165780101519,2996128589356387028315911108955255495766326178615164335725861794239204255944496821758652493037282774046678789498414930431]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 63324891983824856337944535044947055931522989423391533520660120291067384333452603634144932711580063318523367358152216789639421411165404914703301157214122440748935976001105923978427999200281807882771370004842935892898432652813478656704702052479507847610755340521559487253159735525785277508488463355856363942315705718871591956628752343713320999326709383794683010835649659903114454837492575081899901349295084817877702758713086214061921334140482179832982273273853476834635180346217020483359892464549355750645972441767091772316823130847106095217557292706644925999312128715238481722164583786278518205244320482026820091477689888796864763716051558936926090258009670576812510154999141344708803811370121009168840283024884009791288184915895206789668225779922806872713023381238277998580544889656304083739380287037014855027298455103519217015437764356135409120068871561503993679261697493535729024784878335036001427132137789134410287526894363014546442070625856299277225621536009540355437944991654773302575899395367592110999844367662607490209165443654926710882064782298841930350726067617245179656033552685415066069647831328666332471151235500641416761815976291744107113755986907679141838626411796788568879598685729471273556104744476442784652335027775763147479201093201205794208373442346304838293742603390554802437233667575746328637793279034714291472767016806885554934297121704240450160582995673508087322095246882013959825290648953579151866987326031002517554257195076087601575714643835181315775860247304192859874621996856787855542065510078388067625107457152963908675321159060391881317933388968370122404354836799380559639748128222164276047324736280827197103769281634588253400003720161640282439429364028262011088727730428882522965995763803022716220580052662823600364635101772268906387187940055640174545046380475226269605476024722476549327521521172771357754764127334045509453191273152612144296807834444849240281292625212221626281438281230637280268639432114818626979662083906743626683835036688965971461307762603811665985806535610972152352634225352973555514675413569799675148112707913965959289559540642278689185910552580877091883593698730577443986057345708404531486497877052922015317346867826885376381900488930323171308656472916541940502010846295335845305170133828763524856141331981081831827414007860781991551310957316233360721720446714721935461481616901365773521378783350242134361472913758586562917377632372426407223508293447067412782137693732346216933138259029073122112577490515802120309133391648174625638214138120448592120549102695271442639816895905624511666276996624041121158908289049148112895048656980727960628622312002861891892330464031516970938033384994180376939530217098825209267849581490041328003626555031221224939009005136218468814321882083352868810521384442526929911010279190400861870848135283259914288742953490565199984570499420284428492399095473916998)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4536115777825355249546074102437,54455112777958980426406,23853123972658047252902510973786792,4437086614293694133112160033450,24016086405474351366305971874011819,3169281252668745956693143198380,2931508511770089520916028693165,2824648595313297358520123523674199400419266740110621494702347979367604253364110482375839592869446469337920159670155188910,2824648595313297358520123523674199400419266740110621494702347979367604253364110482375839592869440423970952323575899593391,2824648595313297358520123523674199400419266740110621494702347979367604250075597885012448349887489649213560159234888407728,2824648595313297358520123523674199400419266740110621494702347979367604253364110482373845750875769095528600477876753636017,3644649025913052998207131884210,5546266388730122256313482353332,5427395123654208079483262868149,5437269626206829298261298420406,22068687852418981315028874801879735,40891843652658051298917663467379384,20991059131032585195288986598684287943274648985135306632251579167451085211158503220151468789203006496568499768175601643526841,29856974740725743968868964479965882,2931508511032147689380639906491,24015403025097441167866622859057853,29856964820279730161315023095765695,15577564092362419610404890259659456,22068687872975737888951016173574849,1377018814961397311337922372282001047773227418799971010,45284896249742786430267034265716436639120685118818303947681286181578055329903231124214195368740348422325790518979603667720899,14274088619335996136739946431877354068587584196,330041766593454182076881607,26773830569670458128924066040617672,43812263020971992040116267060927177,15745110173908939150254142969809128699843418826,6669938462343471475432667843990904493600036108279608351435,875470296023690596394677211002133566475328172980013970532478327500,206045106198705684326987515821158079193,212690516010896621932307325074059074266,1617136797513722120375236280231242420722410,25962752096817538832985289760185094,889048991724709349664006518457084469592475979370535703,29856964820279139541230102888487877,27586176845448406481615040281189318,665273642082166178446395099400675261639667164391423806924468652892529950217217095007888773543675018976202,388070205934956382462778317,28559851264042208053654481267596240,26611551472500956498200064340237265,23730502933619548032018248650152694586293918684,198000183160171766043374608658456494713805073185832277078400442210113873095706809163252447667173713512859120249579063273175404080125463075839]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 421606648568397287139746985799149994116883334019019876592620608934331235196369561939095437570307575190763773168702487255569069139031795328498941649116721731035909000698714316156223558545003961363226654578516896582399044378357638530214989049749540245587990290321910884319038910147117558362120922029446421553159812128041753133191160848951526111276197300210307057787846989213043985226638759172086876450555286793517199450919661988400734505571776588801020851081282896361233780189264948769783507354825539744283555327901520626545422273799208820397133547207358397201568139610928498093722998285833262032470717863457687668152135456375073494123059554614981472247764931440633472314159132129406792743814178617701148611586354125348824965658327782232619941012006598587477651509273341840087319533985184734440098443259666072272349061128224227889901712159271380456172855276918927849853797785822289406797693545664898496301063489686918821488948297425392198712703307924398101610159046576290128930727732985761923050266222739913988008505977837967930302279880283965466143264845896124375487587488627933936101073719084057036767117324777239991169078629247088380584134686336703508803827577624067627808589265381063159368102003401880961134262375635485467790776467841253554391153732966538746417114243313252270448003940322567019206004333993028507766521339686304801147671799013898849580014340715142403172918853390501053788487946691830157188978905954865721325622851861577335629247371576132235511266494420050203642282972168928085251380428012537861895551078755798747558622470497066621858156840250005306913921875444571561155411313356824708713549232990231178086144147141650200169352268902964445896157929134294599793016685183068649116680747122546524756736176719602823644471501686560699137193175284207256523407983583106290763470068296944158951387988509950631542335780060239657609116576710575806749946748228474070986778986570559084546843427674523234202738535095121995744044059470313792590162137942427915264549287479080364368590334850487519521138907043297528418603890827486868298898659305072770188901101111044589219362909945620531256761993477414776485373757087681868327264129342987469735977230713883926145382513202162128879862628591853519753112057811128905390681268893246843975095221836478191005038981186768980811994097001208459847253147060912978858983262372500710708822069684909390240075175322561787434526837044240490654930343316836291253668866280105901967056669079352855236531282405877832260868926173912763120681691912049504504952956174025411485817112400444168567335389527450248774581510073427523280365466687294921380316564153205624548834970241628452433765595901744491580126940799543663301766608817980328815205829906224834884612896667726922215894827092818874430502506840960069203821751408901895566680375965204725560694915052748583636365596482418534960635013707925159001393207608658390807049345556215117207658738317775776664533717273573234889759475616518510687562544937739409161387570170372370726651348)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4660955911744899035612835089075546573299729764906735382715661853994033624863940796347825227588821692436290595,244591987919674398055284646012853328932,244591987919674398055284643804702350373,4660951431707867741037375552362983679786207952774741427115600396719308549531516778364080183952447059511057473,9991675835614252638611677436961386096025934943,568963797815901823854672867865088612697566679612869308931489411759707959316880895703422619932197096889453,212690516020814649356227553649929002096,212690516020814654078954333288272796795,4660955911744899035612835089120010735566859183949386640958998010609689298975546772938976939847860334218026129,4660955911744899035612835088779107064386853315050348892868387583634723894669430117622850000469887114138459282,568964344695422250531621919836824560012626620008326211869520695955740894420535767760762603708405979913363,4660951431707867741035386259239476123462825423503673674150774236198278270938960703602699644810583918445173908,4660951431707867741035386259417344533217586423782154143755198572116119158661754922456507545964396926008925333,568963797815901823854672867865088612643633622242109459693818141832208239165566744971416406331083087518872,568963797815942567064094467692059772349906967884202016197669001603447234793345281189666484460678753131675,4660951431707867741031407430514586302109448480839706066635634750831414416993790775518172763868489640606538908,4660951431707934502859934494410482694888909086464206757181839421772757723290449022602623382016793381307522205,4035078225666535759921336570110133535456281411564927901029970264560014747905617110974963993490747859634713917338033429662,76360477407054610804178405997418185543680834727412194724251468881126519962807606754453206052570932694559464987809,38182514128553313291812771994785738238721058175767546781213546639660095899639207424806473660991633316607130967202,67492380614500616535667727262727332645034266745332427287053514861439225232712846374468579118693185104876828466339,45284896249742786430273754320695988604362056605947099876166051154158971994051757943667824550041818536373064497782600394448038,5497680695676698848439658205049107644882613705845839940056740285490325052065685492037773058190037772279176353287266999463,4599945386498047025108113586679924904766247575805057435949940808568836181917044116496929047979691095949735253284355153065,180786691213895330036846605238414875820,1481004571746467187767210688394810408148142,4437010450491282843585693621425,1595471651057511637145781069908116348316134054427729078,24015403004543193477223899436588217,343610791872621557239770770623390915770,116933333969616434252208668891460359412122296523963,5538028350021806774994508275710381900200587847160577639444221509501102433168457515156904329308290407399931837575713627329,343610791872621556206735088097146543299,4516285765835365080527230213326,233962301564954213651421284744609406160,244588336937369965121498335066463706321,2836646320513669412425570823782266377968850,334986226591506929302600382357087984861,670530014115197424354430248355126553001382871613119727,4599945386498047025108113586667702687390434243694390614071939348014848245883520733047602604394051344094778316172340337909,1530005232583052626827539876662878144666878,189558958430671109824486210813452627871618114641807042843456591028055359844833632842734670575516955019129032748398046434203639077,2814904139241617774875387894919342241979735,196214311653608058833038974610208112332060039355774,212690516010915964745403122748622675360,1481023850745019897055898432343699773169057,116933333969617100732574493059120497116948065426850,156867321842132405853503949265734344103,312791155741108742486530277076614798142206034314752464038520756513087645354663146622635954455335596481284305491959209,312791155741108742486530277073630858723747314461820170549639831472484908449879060317993170593976639499209105238760874,312791155741108742486530277076615162392623326638953261437628285922882640805945468898796189170162422525837781468552619,38182550829014212899740341070392485415593600589486230732926243308577676284541874871626936629877173789533589839276,37848016598389563452831280074453719276425608421047904761624059861881989612065147640438329957661268514637362495630095234997677,312791155741106502741788099272404908492357168464842470958053992448176903692913107003725204604906063352139073175264686,312791155741108742486530277076615101684220444584919783685911796439474513145947470617982615171873558750019825365523887,1486468365370321746775119793369729260953008,16458891953818143569227199245614054489710501303,446097317110909466358947257,38182514128550852534578176545339628177520559737146732458364283227121590625733996803981712842059962643869549567419,40288013329350044786108,12132547385307178685761299984929150615064681918,4660951431707867741040857239961850973237153419129844204559952365596167468171918307839246360063834301185236416,625545331550394435723434538452712693783498876589193010212518243230581602970508672090288068116565863048092384839704001,345595068398452834392351934956759006707743606631543044324376140883371191770563,25151990502771689855203334876339652,334986226591490000060922708293792308677,11539956796952614038466908207325613966892398555252982523602453906512532514017040874855955725441513308738367607729068489277059097201581511,2824648595313297358520123523674199400419266740110621494702347979367604252267984254377662404216682844800743923725224746442,134831242885678234715287371766528706132179909975504,27098557114181036642074975015214545,40891843652658051316932061976862162,289791500822561956476607513468725763539,3238212052350653812332204328565306770917383683493426822929133266938567348712637420909747154036038692316049997684531109339,232140616978426982589832669,117291929440570952916515340009386268936195962674662,81210161378834036192464308740282411276476789091204237840377953715743096302174090677993019442987113959,47371563053654512606696,84176427118045890822061844523424130972739972450176534636217841362718502469366559446823998320926103007001105767914,1104537541719606767881145787784713431365877260693380594,6694332663857071233732945315622353086419219979769395387899,1742442458415276322546730273846432054681085,11539956796952118246489083757189219493754570205950169963870538780381684440677409538570518239379776508605766815980112207238663614383627775]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 17367305789695644697542185593519752448480289395174950634722195017684571265971775276329379823118931332319401919040627838206872490799244585128355140601123756543933392709186633531908433134897686662881961427899941678110853537963211181492064377548623705205514011833828747029934428740540031344334135968925553873403400882704010802418860145678312761932034985835818547872768040505279185579558893946910421916544288532881830497635973245903772447682522369887879538413374711906573581281329423624688475808105073839568194183394863941701251436283887681738724392444061497293941326121538645844293977464254171186179870493499881766854188978762327902043598906914518784746470008917584353490021192409784534375919028406471770707780957876524386800755211193916834442663168153435592284341328101688947553073305710841816053869793019246474127260057277731027103665518915039374926198321263091683136865913736735968072815198948732837413038919932754877873324364687542805954473683511738407219622952847475554223002116595952483423758784991162657862493885660716250314817855727935757800887384794779953445280158221821311725469148266308837196619621467104771987950401463618317852806785369630470746105462739166492764520192197643071215489787442283642073601793667007139372961403627409426988944774553772790086550939017081594242402854142679672827591922693271096011208299826476734352669637606136630717476270127553132455500669852508394416783254073514811501833716088572424425828498523585232361313528319138439151738120184158454185791010521104520584980959686746774086924234078115717133560516601233557698346133414139774088824532616316146893931218213037375575813549318817005480803552284953553718589015950613269846251032644310605021379384303446877283978812428795293707201148531914713102826962534123303535586824672882520089457405929987530657625732067359196724045318725301887319607724552798627425203121906401229364920394887367573013183318852098907270688778288625903102869149233296768509797047234018694540899616098691829989963259987054781072569285411422935039582276004836937423544187479243310748391480402816498449229031280815464634467564231341192315762260963703782071878481834043084650950353843369615006330045163630026027677455247572923831241164952620555473665209210299879004769092335163295786048224468055000820303106912407349135607216227952243663302558085062525325630178691470795359517588385149201972115977226338706908108497186615014622719688915935274890060948506108505949677776042960331847499609552057794734447741339682916354585844784543087043306659870689419927169514618942756515400959266513133663254026143584639916057841791180469068420050274512975480383944034921274494270615226866574981064578481801830043254325714266483363982602063797618269639623646649560102065799541986749333941505992196773990930627306968242833312576099982127434040832064127493932649306632452156506570664579238478953595496378931236412918266704899308820955762091872591448406580769782614352986216835798662753055757010807454556209651466769756861031553839556159840617030361233708933603751335406875239646672560564735811523785461629190560470160477918717454142082896259149658263624398827529824737272389903485748431907271980437422883887086316610024182285022258688220320834341377885398630947570750178017384130854679204619738568229431408784458897878225428291278472)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [312791456391284432074672902570641871793840729500646665169011795396473990557205980599604477546755600257588355330579968,348932653486757012514218377358037032450,388068877769407265973050888,388071239078751689385287178,2824648595313297358520123523674199400419266740110621494702347979367604253364378107665068744975687825929214385211448598029,127612784288133923303524505246169734670,37848016598389563452820081350742830255373124751659472810400782800318757539219810571002112895105563305599479811958300513246746,148868110692537242310901766139580319566098846305882461758643287555069988548214172838156874436478328578685278706041444263138589517780000808478,877118411683607419385992169095189061104055598009443464970898611746,25963197755236404044468907309571634,186768216868048416360783676347496111667,2009142084206316353665429595411869469875764,1922010519275993548615007686744275989667382,1219686991570862150468904830243320515010103,29856974723800044444341828588969528,81851808363671560590140411176162909290930966699577,16458891953818143886143477998843851591206936122,14318020414761881342623731065165569923802570299,106865794048233695948780820208650377383314146775401430406766146,11539956796952613977944194925976488721068747112716459695763404382784201885681760477798251414600327782387447726548749354339528902787046979,2060145019929749903983484870212,16458891953820091007365321505732923084446473797,234620424716309014562779574406723247686,2009142084206554078047524597867788462300743,2923821086490274352327569886786342701538888,21294430418506025786934206514259845263562551551954648928951883,877157786054998457443349579475537218708819046928726010706394422865,27098557114181479363932744042618451,38182550829014212899740344054331903874313453521771492091064677881103806222715392761885884309505987965417099992671,35339273541604490807566324430217932508003237424806448085807211201796611698,204715715527662235232439632857025093235,233962301564954213651403263748224851572,233962301555014424677034017337763700342,25513157709174282682218376104739414928141933905928956340706943,36348613544294680118145767288315520,1408686132440323059216875240782184002905206173704364391577884659973781533215264265151061969663705584768403507446214661009323570863745,25962752060549764190503218990456451,244591987919674398055284643812219461254,25963197756447100751516811624717965,244591987919674398055266631612733234835,13070103765463135331502226614322835946057890073998031691413,233962301564917945434038917296322027159,244591987919674398055284683396248673954,3307929335227231365466130161353,29856964820278106415418404123221727,69453621983530474570522034425096878639199922065636897349190375861239354487111014445649447898922983151,22068687892321207279888501615795959,29856964820278696837386727805329145,941986671073048572063879070445656477572860,29856974723799896870402433857527549,180786690887019920381739585985157635838,5516518345920857878089835912962,233962301555014422905876326294680805123,379096925802211191122297474736110096642192754653293261027199202139734984788922643750342527234370825123776876858185587377511177988,23139521292806531960996851905939041488234633134986211284601634646979414043560985457992243158840834666385346910937677538893573,4660951431707867741037375552185115270031446952496260957511176060801467661808722559510272282798634051947306758,344805736732580243959976016073510668996492521986159850427532712325147003183056382447808636454829834316145375869771529,233962301564954213651331188545892687626,312791155741088583961929295905162871151029203658277543814308151270913494677828388267911338714911395348136394831798028,38182514128550852534415197254048202044803369587192082985145052963446002386074925685702898278000971211808717250318,312791155741088583961929295905162871151029203658277543814308273876549651546725785900366159553721792879633655775993615,38182514128550852534415197254048202044803369587192082985145037996937682455788933968905382331093943266676576460560,38182514128550852534415197254048202044803369587192082985145037996937682455800897264236549940700408311722648117009,4660951431707867741017480133550805913672286326561533567522587646110556940405382937115189782171894729278594834,38182514128550852534415197254048202044803369587192082985145037996937682455800897264236549940700408327118495260435,312791155741088583961929295905162871151029203658277543814308273876549651546725791218089498507116455779287715190775572,38182514128550852534415197254048202044803369587192082985145049970290649132385749204655400914342339844117006229269,38182514128550852534415197254048202044803369587192082985145052963446002386074925604652495280496741430889065586454,312791155741088583961929295905162871151029203658277543814308151270913494677828392920209323959697770544526754498846487,312791155741088583961929295905162871151029203658277543814308273876549651546725790552907573333879202679058418068725528,312791155741088583961929295905162871151029203658277543814308151270913494677822947073272892056321583366737297856896793,38182514128550852534415197254048202044803369587192082985145052963446002386074925604573259861770940008735984164634,312791155741088583961929295905162871151029203658277543814308151270913494677812054714299133668663825165377565850967835,38182514128550852534415197254048202044803369587192082985145037996937682455788933968885570452695901255720144838428,312791155741088583961929295905162871151029203658277543814308151270913494677822943750040603697076801513586123815886622,38182514128550852534415197254048202044803369587192082985145052963446002386074925442313983032557576617160658231071,312791155741088583961929295905162871151029203658277543814308273876549651546725791217521571226335810929359843296911136,453161253772665061793743376348905606960461805090408211879147596514679479360799690708733077527359228957762603244953377,3228125138764376825653860894299670005783283271145144663058228481296897832303833272566912018997195028693309658049223434018,312791155741088583961929295905162871151029203658277543814308249356620997692504057483969136821390201231135993271263011,114632280552881329773004107718750503983344391928792295728085624193344854026532528199816962074327366754308097508788568876480635411585787076388,3228125138764376825653860894299670005783283270240187668582138503949686077172598219084255495723890541124321668754938371877,312791155741088583961929295905162871151029203658277543814308273876549651546725789223679577548962001573649253681700646,2040869038460854078043014711649919653896731037765524892148308702874376160474175210339711726302547080287698107919721708019943932534567,2824648595313297358520123523674199400419266740110621494702347979367604252267984254377662404216682844800797966919947886376,568963797815901823855887250849131463933097862511870378028293780300437375505844810027537969135447280033579,9321347339181466525010233219956230874786595484534532294109130092963466529460712871583440166129890251881160492,233962301564954216012694591572492164987,2955837852689190050628868616160204281463132755285846482009859061560231049083320227199679177200548787309123346738169827495539208462204,25962752060549764136460023461879679,3169263123504034410500541161344,575683852328296256066370074203290652060109324259401658986906801977670182162564969890040975025646979882881,25962603507745050016921226989838218,4660951431707867741026930064288885511327922276029231447083351680211999660515742863755262796064244375329283983,11539956796951374457588558358465929955784322296803307500529025813765423330234410659351958086572252227286810703778277618226939465245499281,334985658634503496242735624575231205266,38182550829014213066626555936427261402636127505668419623985298318269405601283982440585484565905466791706002300906,2582562669242649678239881768908953703485699661307549225386809079590425580368787179108266449760931600675807486894330191853,95279745238762772169580138289149887578560116746737605442839440182742935761267371386932996461836020000973038454952129096542848816903513808895]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 38049903343423532589905564651651440445115816582638489656343713504102305667318223272764029020626172255423686915471099762028232301160321580522637226788446377367650784565530331355679268057981592782023039958690927608085740976277689084226698830234070468116452055460317404020822489475833110487117103903969127566667294128408161749139327096448736775873809403226593566002023599643687147839812980265597060697331683479987646353704824607872074662142418011753969340011918759162649304290616078341136336407029410981028235034287068890942002743679902005853653283517338565904752180909353744171676421618654393819876469443986274545697957851474759721024668287339122314657654421589548305224215563298127914922037322816517832937655812189786534704468374525133145150598447997426427809659370387967440184108975137133006331089306576743527236343449540810022171218706351399234431611948257417913706586966150847501554241454960066164346485875133829314070499433278333209606934223406942887103114020130469471554388521752904476294061499611675157526982022905721163045136990117720117678447210814434888160201834120135406073623442063635114793307043940253690105671734767938940947038616196445797623568125092474480796297084241260305620275050969493980508217382114778932797013471445018550786664031390340186352883328765359333859197413156235704651413257017138514409328523723179060475253705185024225991382117005363593811023852183820582950091939710722791464939775525961473866729735957436919142278988816313885594056706348960185522627539338058474990248213599038725249669986790825520855065518481576321619589522430177505384265610801547096523782579242821335616208497860094488052208534445151910630030409278785934367082592235683192803958078712256870398742522627840515957246669802383248484235985339851784368709058136959371871406616787830315639390635436751754013733434858586839181042137157194893219615952431354008168037415145686296663897500151681283435188764443555178917159453932568283386799064547041842191797655759452673893668724229807380437203583454325861518790078464207565935245119283321919161678780405403959492831798868276876001787510972491745047091584304263583878692175653428561803953774547756082487102197973773566483910577272552054643809598741299736455063358774819608485924854682633868296145349720674561586108770778280448066143602228750714765298685284828893449118475581343149678781494083963134986578248821996094308971551414321259874076992462522631375253004224630855937230123488830535077570458576635982336762759157469832387400894319523025861982981744237501637382522592371257531281575409671424335953794288005923259548726189048854254571121936331336814370026645101578820985926884635599140497419635858051579271189700724463359912081780258125296917780741439619197679678636587106375699701691736673195981949168858709684267213841150385782888302211613333313936849300294262263693676308251487629660325322794947948574012577319735885888511500263108682720630778034893271754914395737826733463469495795073910272493828969630244478443500901305876383674922212492309390843889613369729189715186914192357778006329412607776407822252523044216478421162780364593487869045705184589619610884070541216084566533148734310419120031371769109052204207424341020009062000983414026355981350149602497758651975686717510584339935563185264060518748433975474955764913225943576748976313710182690227002301701223770672292180382064330860607389960668319217342)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [568963797815901823854672867865088612684070250430178192064025862319845609669955457271217256318787662225449,55317535860921028050994064495716016474665747678215311128465639549172697516439663443423864560683093515134990131244,4660951431707867741017480133550805913672286326561533567522587646110556940405382966825750725021005930205126702,4660951431707867741037375552185115270031446952496260957511176060801467661808722559510272282798634051947307055,69453588600578926522127135218103072399332856904091656478017532263560384899787556010123356564900388912,38182514128550852534606702510131733590051085010312374643941766895752057324478706444120825342478983882739701358641,3722383904491949172892689173315871497354203519648906231584881896289938774917390331589557456825397487203141705065774030899,568963797815975158644886902781391039975588516420021710684435217148603040236657403503459491769240179023931,23775039039284600272171848396552009988085751871,568963797815901823854672867865088612684070250430178192064025862319845609832244482138664424922197251956808,492563259969059541006022559048033069817160299589576867265460018998930864239231695477988458750479828868826315672887369,2743953286623081465093376049549105279346559776721787792976670593244983626147856997064025065153665834442957965517725474890,334955235183481624156906256048474765545234347744358861447347484526975540301252074836917122211140848931025139859038283,40888090232358596698841095709042329778470989714887556329021909732296818884429520058922037975645943196096957358156,29857420399139886651762124353085517,22478465324016283362044936597906270448407017690904885600064885499862905865403244519948495327905431884517733619107590635102286,4035078225666535759921336803733715589305821673519874873616989554127827100195531661896443760328256735967861074161607745615,4035078225666535759921336803733715589305821673520095783419980186470304601717154700750183543089655033418771237143989821520,334955235183481624156906256048474765545234347744358861447347484526975540301246628322932763642741900588321804138946641,334955235183481624156906256048474765545234347744358861447347484526975540301246628322689335096491566662441669115355218,492563259969059541006022530531022160089878101997550534930369034990532754446505373156472085259220517598677156604518483,5416985386986482934854386129942848039883169288830274163313397574866341247867489278530717425891485301489354581487172821076,4620119213670600991745566228645195714539077040805280656580966098609228116412527910058373976029212058492024038559896936533,3307929335227231365467203903574,28559851265248772635984466669248599,30994037522090575153813840025559128,28559851264039846546127481236922457,297767842154862019380240144239126159451,28559851264042208053661078337364060,344805736732580243959976016073510668996492521986159850427532712325147003450681671676960742702231792578207011418775645,171958756401406623439559965915793945667139425501021043893784748522082525257044975543372836575797994945303961496636788136220926046,360820050377098394852156813496118686702042572666729306885969123725614141733803738671835831611443453489520311477248932013104275552,148868110692537242558959147516681025337301606816092364957885782629081952081961998019603651659939777217160299901364959131786038826774470697058,107074924672382841248675162690233555042119705486791691966160995,2332246036804215900374415359562191453559487294068923375087175944216676,22478465324016283362044936597906270448407017690904885600064885499863028471039035924141041247601416994406329605551652102840421,21294430418506025786934206514259845258726553107556761010806886,38182514128550852534415197254048202044803369587192082985145037996937682455788933968905382331093943266678992380007,337644682622688423273093164504631353450,2902226445225170931660717053682197175836782,76360514105272211387500395981534822549490175725999213903585256305962734439231848349710947779454527184947132866688,2040869715382166119257580038411195079454275815586536049036404740234374596003269810119102165289621758778222068125953470544617693880457,23222153288905313035865841319443137868213972959239701971760115394546612380544094784001837842191525367382976481669404208243120,344805736732580243959976016073510668996492521986159850427532712325147003183056380453966642777456467718321350692151731,1005714842826434664493398992072431953459465259728454369687704709362718221429155871403169453733795546112448,312791155741088583961929295905162871151029203658277543814308273876549651546725802516608671545478496245531729375371713,8238815992434152759282343196482852093684789192411988371869278425012400757129280771333148693760677530948444615,37105004460405053269999778413300060979403736364963927852549929198993871564539577367268527114985010523000442052538259965321691,67493591584009604035603661985503230026324665615872001034499673649404251388101784422436979399369217025004733047285,2562385147830997679816124792055094240469231236368609638926812375211323348401171570104303237969101793620967139750273196534,217312732224360907002883423105900487207780322296308597294558079966565509830456537195542860108022421227112833522317905116671353343]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3422640612952291791005275918810000290147686404321710301741994250613624517597909376448233502337714736858099269821296943688149100182305258187836422401571355707298856631636566267828031374253089887545163534445985706854013340119108406842487704919750667498382296000364032123368651142780512253471608562518811132336034076169005145303221078358229493149763311350349622641671414432323431118108670630785153075941815704048071000468218015630793459374462696477830093836677741644131183860537467684052928360884878725309890453477909485540454937263827315104235351122742522060480821425469910306069952385819049016567717252743324849485827836543400249960077129755714023486344539190721800345098404048659307012666222248962959282445916948497592983879763156668770930754826624244429937297600221364039328641357475902334583868220839802352105787143219856277041469891680019731297707270253495855487797131181049377836757742235934629992434917419371335906803271768147681751703042393853772477865264284232858460805436724627871918716425737952623845893021812546483010646865128928995357210133786171423790779802406955175529321151536363311084773428589860883935863528440041837922103669180277411874788115614207805842045035062874572898640667037527662600858428219949584211178900084409964614447626052757548255459343845503635252481985225278837693844766717730602924922278565814965939053928884358589189220131380979147926090820753937940376334524499941462408491572581585524337453575565260767831887816879641791619671201899161573797838881544133884117122033370216400452796112121807868261169380621107021814611704743296311358474348032532271903369241234306706820636772906782267288557293230510814844165561917660845484172310185863069230088553750657033529725101992123388373241772159268223435117345874110721545537812560825317355279937702264340879500898438470590512751523313599465112586604058370495411962277469884998523114726308592443711968596455282646478900214688807773641005425894071736938235024226087815110109024718997899655494782317845391866221637354395464838419207260551109067944830101468227935225524330838121055694777414923338156478472327080507871426372833784018497388601622558804511643585144861702123860559286985042192696602238596917601848644726390967248088137835854809381448413808693930228200904006001498977392868106930964437854358588785332129812765079173625003878350300139080146670206898564511997422158526750693987676661065939610364731935679739588495324846754054246642622452790400762698707319971548639193913953118641883148171404402020146432244094977503133820182599049289368435241828925724840644535570864053513088789108831438944031481393081176286573282720248773202342504104200064630895365386192579701285581114002542833699240606169694879975397855102381829333904212707377769653549037006966976383537993994709672407888833033118248990959657302620912891005319146891655432722815939106511512333369388760245837203370687569175473706494097607743477854872733875289106525885887171780111203449807640267115030535871571499795615223316771827083845074268021789537803437524)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [620619780107341599813061331961729205515763340414121219801454077029333672890985080324957440156362781956456130701009671,87771913553183071965581815421635275372536297383883875149655265534972955299772218447663558974056276863,38483182627598191473482277525791218357331507238026370856143447251296804777967689742589758569773645824752760234881,315254232121984847911132061132271806155008780002636488647244856680846075053682025968255812412503338567090374734619522,315254232085284384550766817491282025048510147726732647612594517086404480514603468724739968401828553123291723290747780,38483182627598191473482277525669808962261110359330411595510017875657756959805949623507618819450340813367731659653,38182550829014212899740331122895736614707658720948932859575199628088644750369409114983158200921687815112139842438,315254232085284384550766817493768762647364845045576491319697797756838426419017648070662366524569959289872215493944199,315254232121984847911132061132271745446605897948603022414060268445880242478468305588895773293365534226331462071853960,2582562669242649678239881768908949724899808386633246162682425495019735899489189339124218006756423114747430304762818569097,397742645635668722782937997,233962301564937288689874595938543903630,620619780107341599813061331961231882279353553771965837553307256189233216740187732607516976179469622459443597325476751,38182550829014212899740331123259964788158163113712702766038856675296332986663353101917088250839485190826788758473,736945473765098159226505918404218640084867800060296425499706017247063196887536557957464154541202692219891,736945473765098159226505770178583730076790512146653901505175848070208784785175301086307003167828095378422,26693364500970226065626353152467960,37007959923414506393562173157524673792804522448610445419339235987442890444156740323855320821097912878255916136362515459700078416802125531624459392788899451698783231]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 580076247552945719633018183868299535651881071647607847517298859662173187966765914617339475667699777166460942614439449425366441788415880374254594765697122831610565313334684876841678735831818289934665831904354947946467946321239462107046322121378167116939675672226899360488822882621921737627702758555425066827671599751888761274175673832635914122735410684337039928051281528979553464331455882827733117894022696654015255927162390178738093548653816313064861364902978308908516027135552525060219999352045173808380413673747726918685359349820811472066267479268856060368516574169696838750377036759943837045156156715632609951173597585116920130329570737379004855154468183137619969952964142120511535448066145913489279194146204245056443619467654943479273219355410092357464033186819937016872852682772642334302459745510413373458421211704553525018943557976065447704822102711747255058185023182330011371174754710479557939103746343324999769085956751488840098441994008788040960014536873909105739936833594006360434401959977534129646640135385289668196273916298383719110818922800830365130865112185360054303358137213141257337847261187328146149949419331514864026415131183209561098029808673404512986895729405500079896102988260057823988497416444044515771457002463153650487223686185120109859735738612216112172299264195974414742742369541389096117169816586151309017586076429810161353655086453077022707300419368580173439219741783434104821904868040097531984925985472929255479360166003716515625520605701706480731145919137545326397398453574594435041173743747615882081498792714428109080988247051158130234702745398283121130651724522654248078645405417130802778544163706196378929570479465016251693191694802664822937433284267842262781399646028558723656124835978799365413006556232031402404848048488677624555893397756863309528170045357943650329045080602159360332689406629844443490375506940416279688207685834018182297515515595455563034811372961851315334891297901294100955933594128322274463361461312270712607234519896991358364804118618671806753041080818959870063091247189594837423734790958565389094534355165653113738210147881337104855290399279992445736763498228378023337466710351292875244725832586481476244477603142947302302099591180293876400785243329557699090275363003717625750131319758942949590688333112319388986606560886258707294528144235519511228689603820873254861022414442703429691237818309148532213188650861363252902417581825446944608502325262857831096167575959795612490291567883547929457487969940581700660577334815419373632442501072961281123839526334212144676006020362187069897830548910857870906196209647457519597756442815780761608437775806889511113717845306046156671981267904507182236266057777744945723153020232583601480761462112388108129410678409032383237487317552443519148697575630804020981015544639954843446417249624690918573170858110629530182753384366871273947366201330035264489282017576818265942951893)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4536115777825301100790985237540,38182514128550852534415197254048202044803369587192082985145037996937682455795580352273222154278597481131434681388,312791155741088583961929295905162871151030108615272019904285621073338274461849000509750667563056307908762112771597357,568963797815901823857586967546969132511378705898884083141961989597574249500167785517681427604990666581041,5124467356060794516987663682187239944669152365629347422855047572806814913001216588692559318727250346518165334619853005874,413047157045364816303260873645753920660072388951356724233843614775,1595398211001709073843195111031020924508327861389730876,38483182627598191473482277525791203524183398618229248763620735059535144341218376170285072318150775153431729513533,4660951431707867741017480133550805913672286326561533567522587646110556940404733919814913557284412815623431232,209001779207431631279467349380397506039778607932851117180007326785,14025871988109093615617188403762783861698231160248253431558491176383390786,1282165818150674208514758649833124104278035169401452670747971968525343412682073155,1712159033125117342537183109549821999934548055428616561824034403230788,4660951431707867741040359491603573989884379237757619095945748586931405835326612818457951911612809935457461317,312791155741088583961929295905162871151030108615272019904285621103270559548047725737733238653315363105349376864789575,38182514128550852534415197254048202044803480055575197742222365857332831976080044645719376185272721747066629497928,312791155741088583961929295905162871151030108615272019904285621073338274461849000509507199419649973599337152212214859,4660951431707867741017480133550805913672286326561533567522587646110556940404733969332515128699623811588400204,44045416305798143902851173522475425622807931233731604844478652798536882535864714193279440564386781988981259834621523510010958,4660951431707867741017480133550805913672286326561533567522587646110556940404733900007872928718328417237443663,312791155741088583961929295905162871151030108615272019904285621073338274461849000509263810504406153500206589668336720,4660951431707867741027428419664487834593971178968294070124542779458169783286952849661893245110035345146225746,315254232085284384550766817491778862506520188122500661910436972388917721348964284974673054036439960176378272939091059,136959585033678019264198983145384728274731474970945543103125426850003998848521671229626220650673548015110591498893811535297359271636402021813,2562385147830997679816124792055094241258470119324144386826460533108963368658761892062172955112199699632410256796452758966,38182514128550852534557796237897253663558708758783916106351445859342095516562835310130564418383358743465794053560,312791155741088583963097479009535665656372224434044622074941875542692315840334141362678589439671800172530936571864505,2562385147830997679825694548046116173057001265277791612755190422089528672581707418059557321989313789548387441051026171322,38182514128550852534415197254048202056563945402564769786990590886905243520338125911500476220117641465466221340092,38182514128550852534415197254048202056563945402564769786990590886905243520338125668071929969783715585331197748669,38182514128550852534529279226987526381361116732451581015367437461232302790240513793757073159072088594306725684670,11539956796951374457631661217696701675856147329626212236589836887025876338103322399724473760998990316135476401645890998152413234189149631,4660951431707867741017480133550805915107903491524019749388499864124175234416275105965811763889613717033297345,774433391252485403091103254887297329628219413512204703261100579822935184893419690651940045051827799066403838309528942308912579410061396640114120,20991059131031532993053694296515332023892063981093604174726982439081807075952121268975973130838675962495545416744797529548233,434691563368105149662987576301963287989330677196909150638789756653582556241909683384249537596188006383797131790099916,312791155741088583961929295905162871247371840737810594095026920545527754963227770029148963019959856938929179230053837,312791155741088583961929295905162871247371840737810594095026920545527754963227770026877293519388542436954883414402512,2582562669242649678239882002516234495502953643055024534665062212480821106049612135470199704761659608952025602544011158994,15700944332681375481074267654834738302412662229,20991059131031532993114173146688064245380947455961730176863768493256013345214684428426034591533345425521312293742059792213483,2817373606657061858912774502334700959138470007989802409242239345075897648465459934848019960489011062961387533853291670442272675177983]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4431031329216859192012252593165387866180104080474195088796198173486500724087874605535986011914796875745997721479306205452970040656384203776539820450297903255510739991733525966621342812213104394201897193271574891509016376638863028648794018801566625007615043537201919657555524565735921528736604927996445388979216122219919276307518518265832023251265187549028280984902805123538144868089810767704719132540027535028880835384887755234263863244544777038384077096228833928397958928193827448182476356228987542308652272626971824765010887067249029329407593027507660416213742315404854920495777234862501159547870756671318307814063925137953826999273353301766850900455951238292697544600985029852826612861638514649096944896946935449069494827348476692344032835666098104525118682179033737970576154397322304452989466250836901817501919813229936915821337241258301908665030890919796755937918384726010901470628906113964529676650633873009483178472084358497740782809133171084888001600177961271158099992809869575776624552712181633693196745183856536850775680874513736810644776637729157982918341811757016325686585373540863789981070848709170160187349529898022083605004109369094537340169467097104956494331817398473229662355973511533702874910611397059101630438430637300645486990330115826380733688577998091194776360034876758738431745335527581789452258844894903518192710656701435351908687147643061600380784067245704301186752706900888696950535479602435252608571337187143952785321536312419648408189852563221045578825611847750926694252827651260883884468761164298209752603436300967291570261831851757400136925193786962718478801408696727993368635652135965291226082761069418968755719793710185807216182732073984369358308306592895070915264713472369283726871690442098629282826013089311047775176979318740155592507281428538679765658715181781730778298976674594038905043736593612768526411253341550419329761096307962044879067949646376711939535245898199455449890925398028252660611260640392883402906980758588565259887145961946211058284648169161899109103352861308346834563183672273112253091213857701856584918703343276292512909286575502875263679734742415236816088077715247656426870482175033314678270501147559325441054788682540553416522834112833877435918746670817506543790072207577654594896473702476150060849908270171023720018163108874700254697560763626524372789383712857290688975369096962686369661889843529989275944575106274993033376010584879264858396433405333058195153370463241631494768801421710171127950095777694526248781978713174245138213197478397840100687148030111842960237845447907405161100941124202801923397014028564757631168305119628685975025334484501807429622445136562376375084066906156196161077265953833481527793009761441612421816104584837436146895421778943644205753344946053342413897989429813233656117033696374932504624847779443810933610995006299200349199507906652805327557879074891703935658928838530571534860670331414028969793741903489977721727841839007108789609566495961373484930012557408033038226198535610826807045601242291321459225093391456535656273538629886215545368684448895240743969872625703380062306512)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [568963797815901823855219339834568804309861075869274513428008355982857628559164433906072079025922801510292,790699347577365460279884451620230479689185713799954568221018626968124997184903336868466072808877996484527,1140099527357102917126845447388907787076162411368559895665416926718476529089008444347882961759248706545584,4660951431707867741036877075489050724362655688779739615124930487059836544120134903412707710429200643560417201,69453588600573953107400686506761394609924361553687961583500420696652668267508401870082748403654174716,312791155741088583961929295905162871247371840737810594095026920545527754963227770027120722059594689896549849948596223]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 59464803971770286719806684384890984746331780611651570759986995255016300768499212609655462898586125879556837499651752499881292370562823818714783847404884535875179635615193955846336373854663005498434376222283515373749413633567786863102821454603452316687462051204890313290725972085987754153175236252893864935372942702857087457022461880662732573746572755619874872203347783353105442918807688348405015735755572692154046582245129888943630180624992546960264346260557049151073526689384640507832749712591122918111809364638420742360545679149946694620594205473628704841745371709569250732854010952811123016167778589846519269356209340275249521132046845931395713358634869624788421723993149197436635448685629285767164840118900569288026403528229916970860228618933166730275363066744034132735217244558346953188620233148778324405990306552896720507167384017156242790121395445663721363025563683917726767622845583687812625520883124519034145661190352331532613555875993518977043937494462219134617613176056734577354827164072871167311032164330210682001691961061332159311801806072738650094660012681571882860771143003246282719721598997912508826443122373284256946165341955152477404745182180629336291338014902943053969835076758750758520505912282695823287523199025042237908670897585171025863917008140173076866309983274975136605919723500669659369998436430113566376399758300061687529092617023736309238339016813172641638251364828132299868585067892416088858761248738126905717245131141226328500919329111782971402967924536637674080456339037298015642770488799817242814720445954431643582072720641178565069229773919369239145348883051232345931448432733218484380561664253076363872870884757094298735993302985396920788965298033928271336749339455974273884032089430583935404013685893937338674573829159829738156181020064813231628192424743068875559957577422338148673106553666900338808017664156487260095968966974945276659009606590396680110598811248301563246175653389162483033887351776208172857063824374491366256400403409520706071542499176779126966011287151358239270587351283430957554641726646421772276615213564912027178185603301946858717857758471412861871476389959461502860047340151203261789308063899046363832164550583659238925632034424658168497904119944342414775520664853720592176370987896205710608947885294465714790127142039083516064016787237659202807582640734281238251690791032616906723016511776401833282102282974869506278092131700196902798273107177330698433554586495072104968746336364504891827554799793903753408013518779329261244060601399805479121540180509205690640176756384782008343736477350392579987432206507265527377317101730954031621153471392913858666298571208313506033872137184592389526959400418193801102252663806632160879168045650062165701743906564556520024540148089236824196774333968826005231699116396975563136545051840136012005030322894979604211931851063622020297043707504825934122838216919971963367152500381404783469929298867106812591338216674138471676874382635564395778947945107898201634438555899436570493825882553860)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8478221264718500135163558540718087740373969293726138071219952773591206897259528320092746006243343]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 16 s12 10240 (Replay.Compact.unpack 16 10240 77678627667399150186922290913453973197681319623569738561720087336924361625681978233292)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151037801232743981757980211279718963195607762557296007775420402561712136 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))) 10255
  rw [show get s13 10255 = 33471151037801232743981757980211279718963195607762557296007775420402561712136 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151037801232743981757980211279718963195607762557296007775420402561712136)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151037801232743981757980211279718963195607762557296007775420402561712136 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151037801232743981757980211279718963195607762557296007775420402561712136 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=76 ∨ z.val=79 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b39,b48,b49,b56,b60,b61,b62,b63,b65,b76,b77,b80,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
    exact eq.mpr (j12.mpr trivial)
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
    exact eq.mpr (j13.mpr trivial)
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
    exact eq.mpr (j10.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b39 b48 b49 b56 b60 b61 b62 b63 b65 b76 b77 b80 b86 b112 b113 b124 b125 b127
