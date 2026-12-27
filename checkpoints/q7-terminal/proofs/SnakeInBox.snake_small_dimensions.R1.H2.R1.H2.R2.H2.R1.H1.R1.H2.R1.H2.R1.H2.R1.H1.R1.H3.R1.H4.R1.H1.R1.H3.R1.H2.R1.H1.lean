import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4342021)))) (.fork (.fork (leaf 4374789) (leaf 21441080778755)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4210951)))) (.fork (.fork (leaf 4276487) (leaf 4342023)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 18143619719177)) (.fork (leaf 44535120011273) (leaf 57729259741193))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43433863536647)))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4342031) (.fork (leaf 18143082831881) (leaf 79716807745551)))) (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))))) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 46731190542357)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4325653) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 31339772583959) (.fork (leaf 48934106112023) (leaf 4342039)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427729395758477246472)))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85214231765019) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 18143888236565)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33537319477275) (leaf 18144022454287)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870927) (leaf 18144022437905)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 713101823203226734181224775696)) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 713101823203087120943374598160) (leaf 4292897)))) (.fork (.fork (leaf 4325665) (leaf 4342049)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 29140078370853)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 30] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542))))) (.fork (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))) (.fork (.fork (leaf 34637770711055) (leaf 96211495673871)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823)))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (.fork (leaf 99509359501333) (leaf 99513654485029)))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 4243765) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 34638307581975) (leaf 65425170161703)) (.fork (leaf 100609005248535) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)))) (.fork (.fork (leaf 35738356228151) (leaf 4210999)) (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 31339772813353)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 70926620696633) (leaf 35738222026797)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 69823216672815) (leaf 70927023349823))))) (.fork (.fork (.fork (leaf 35738222010401) (leaf 70922862534689)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4342085)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 4391239) (.fork (leaf 48933166964745) (leaf 57729796874309)))) (.fork (.fork (leaf 57730333810761) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 827006209981051255051862458382)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 69826438225999)))) (.fork (.fork (leaf 4211023) (leaf 44535523123217)) (.fork (leaf 831958574674898568059919368208) (.fork (leaf 4342097) (leaf 4391249))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 117105840791621)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044)))) (.fork (.fork (leaf 66528305946709) (leaf 4342101)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 4211031) (leaf 48934106603593)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 51133398278171))))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 861672762837928402911926779932)) (.fork (leaf 4342109) (.fork (leaf 4391261) (leaf 69825364451407)))) (.fork (.fork (leaf 69825364418639) (leaf 4366867)) (.fork (leaf 124802288115811) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328477483107)))) (.fork (.fork (leaf 57731273482279) (leaf 65427854876711)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 69826438094895)))) (.fork (.fork (leaf 4334095) (leaf 65428794531939)) (.fork (leaf 64329148555347) (.fork (leaf 64329148555315) (leaf 66528306159701)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 64329148440629)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 64328208916533) (leaf 921101138278638931019851006004)) (.fork (leaf 4243829) (.fork (leaf 4325749) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440148023) (leaf 69826975031351)))) (.fork (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827243696219) (leaf 69827243696187))))) (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (leaf 137997233119291) (leaf 4268551)) (.fork (leaf 69827243728959) (.fork (leaf 4235779) (leaf 70927023808577)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 950815326183445870738781503552) (leaf 4325761)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 78624276406403) (leaf 91818415939715)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56, 48, 32, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 965653078595662189055595044870)) (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 970605443289509502063450554376)))) (.fork (.fork (leaf 970605443289509502063450570760) (leaf 970605443289509498214958530568)) (.fork (leaf 4424073) (.fork (leaf 4456841) (leaf 4473225))))) (.fork (.fork (.fork (leaf 4505993) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113811198713999) (leaf 985452865374135659451705769998)))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)))) (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4571541) (.fork (leaf 87421711769627) (leaf 120407060602907))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 121506840682651)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (leaf 4538781))) (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123705863938193)))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 1030024147065341137164166103072) (.fork (leaf 4538785) (leaf 124805644050563)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 128105521160329) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4440491) (leaf 4506027))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 4555181) (.fork (leaf 4571565) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 131403384971407)) (.fork (leaf 131404458745999) (.fork (leaf 105015105675311) (leaf 131404458745903)))) (.fork (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)) (.fork (leaf 101717107974323) (.fork (leaf 4473267) (leaf 134702591025301)))) (.fork (.fork (leaf 134702591025205) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4571573) (.fork (leaf 105015642841255) (leaf 135802505322675))))) (.fork (.fork (.fork (leaf 105015642841143) (leaf 1084509830362486425114991837238)) (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 106115288719541)))) (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 136902151184567) (.fork (leaf 136902151184565) (leaf 1089462195056333739222426124344)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 1089445269836591205483652775992)) (.fork (leaf 4424121) (.fork (leaf 4456889) (leaf 4473273)))) (.fork (.fork (leaf 4522425) (leaf 105015911276699)) (.fork (leaf 105015911211163) (.fork (leaf 138001528610971) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 106115557187757) (leaf 139100906021037)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 106115691372719)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 84, 76, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4555199) (leaf 106115691421857)) (.fork (leaf 106115691389089) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))))) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111747322053) (leaf 112713432342661)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4506053) (leaf 4538821)) (.fork (leaf 4587973) (.fork (leaf 128107668906181) (leaf 128107668906121)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 129207314784459) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 4407755) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (.fork (leaf 4587981) (leaf 131405532717255)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4407759)) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 4407763) (leaf 134704738771141))))) (.fork (.fork (.fork (leaf 134704738771093) (leaf 1158785629363639204299945443412)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 123709890961621) (leaf 4473301)))) (.fork (.fork (leaf 123710025179351) (leaf 136905775325399)) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 123709622509769)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 136904298930377))) (.fork (.fork (leaf 1168690358493065901385463300184) (leaf 4473305)) (.fork (leaf 4538841) (.fork (leaf 4587993) (leaf 122610379350171))))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 123709890978005) (leaf 123709890977997)) (.fork (leaf 139103322218715) (.fork (leaf 139103053766861) (leaf 123709890928845)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 123709890961569)))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008962797667) (.fork (leaf 129207986053219) (leaf 133606032564323))))) (.fork (.fork (.fork (leaf 125909316690019) (leaf 125909316427875)) (.fork (leaf 129208120270947) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134705544192197)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4588009)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130307900334283) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 132507192090831)))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 139104933028083)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483601589) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)) (.fork (leaf 4473333) (.fork (leaf 4522485) (leaf 136905775538359)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4407799) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775456441) (leaf 136905641238745)) (.fork (leaf 136905641238713) (.fork (leaf 136905641107641) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4555257)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163771)))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 138005018534011) (.fork (leaf 1252872095844639916863203786938) (leaf 4588027))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033)))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 137998441078801) (.fork (leaf 138000454344751) (leaf 138000722780211)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100617461096501) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 12885426187) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 10201751576) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16644202616) (leaf 16912638076)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 11677319203)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩,⟨(jointC h 11 0 32 1 (by decide)),⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩,⟨(jointC h 11 0 59 0 (by decide)),⟨(jointC h 11 0 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12215148598) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166)))) (.fork (.fork (leaf 11677491246) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 136351656640566)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138550679928886) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856)))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475)))) (.fork (.fork (leaf 16643981379) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 113263388508236) (leaf 116561923440716)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 59 0 (by decide)),⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661435084876) (leaf 136353133035596)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 138552827412566) (leaf 138555109113976)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963)))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2482187) (.fork (leaf 2629643) (leaf 2629771)))))) :=
  ⟨⟨⟨⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3088395) (leaf 3285003))) (.fork (.fork (leaf 3285131) (leaf 3514507)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523))))) (.fork (.fork (.fork (leaf 3776651) (leaf 3940491)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4137099)))) (.fork (.fork (leaf 4169867) (leaf 18858770448)) (.fork (leaf 19932512272) (.fork (leaf 20737818640) (leaf 21543125008)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩,⟨(endpointC h 7 0 19 0 (by decide)),⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22079995920) (leaf 25301221392)) (.fork (leaf 28925100048) (.fork (leaf 30133059600) (leaf 30938365968)))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 34159591440) (leaf 2302099))))) (.fork (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2629779) (.fork (leaf 3088531) (leaf 3285139)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 4071571)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 35 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 22 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4169875) (leaf 18321965080)) (.fork (leaf 19932577816) (.fork (leaf 20335231000) (leaf 21543190552)))) (.fork (.fork (leaf 22080061464) (leaf 22482714648)) (.fork (leaf 25301286936) (.fork (leaf 26911899672) (leaf 28790947864))))) (.fork (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 30133125144) (.fork (leaf 30938431512) (leaf 32280608792)))) (.fork (.fork (leaf 33354350616) (leaf 33891221528)) (.fork (leaf 34159656984) (.fork (leaf 2236451) (leaf 2236579)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩,⟨(endpointC h 11 0 19 0 (by decide)),⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩,⟨(endpointC h 11 0 59 0 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 25 1 (by decide))⟩,⟨(endpointC h 11 0 31 1 (by decide)),⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩,⟨(endpointC h 11 0 61 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2482211) (leaf 2482339)))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 3088419))))) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3514531) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 1 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 21 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4169891) (leaf 18322145326)) (.fork (leaf 18859016238) (leaf 19932758062))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 30133305390))))) (.fork (.fork (.fork (leaf 30938611758) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 34159837230) (leaf 18322194484)))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22482944052)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301516340) (leaf 26912129076)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30938660916)))) (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 34159886388) (.fork (leaf 18322210870) (leaf 18859081782))))) (.fork (.fork (.fork (leaf 19932823606) (leaf 20335476790)) (.fork (leaf 21543436342) (.fork (leaf 22080307254) (leaf 25301532726)))) (.fork (.fork (leaf 26912145462) (leaf 29328064566)) (.fork (leaf 30133370934) (.fork (leaf 30938677302) (leaf 32280854582)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 61 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 25 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 34159902774)) (.fork (leaf 17516986432) (.fork (leaf 18322292800) (leaf 18859163712)))) (.fork (.fork (leaf 19932905536) (leaf 21543518272)) (.fork (leaf 22080389184) (.fork (leaf 22885695552) (leaf 23019913280))))) (.fork (.fork (.fork (leaf 25301614656) (leaf 26912227392)) (.fork (leaf 30133452864) (.fork (leaf 30938759232) (leaf 32280936512)))) (.fork (.fork (leaf 33354678336) (leaf 34159984704)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩,⟨(endpointC h 31 0 1 0 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2482371) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2744387) (leaf 2793539))))) (.fork (.fork (.fork (leaf 3088451) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3793091) (.fork (leaf 3940419) (leaf 3940547)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 1 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 1 38 1 (by decide)),⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4169795) (leaf 4169923))) (.fork (.fork (leaf 18322391116) (leaf 18859262028)) (.fork (leaf 19933003852) (.fork (leaf 20335657036) (leaf 20738310220))))) (.fork (.fork (.fork (leaf 21543616588) (leaf 22080487500)) (.fork (leaf 25301712972) (.fork (leaf 26912325708) (leaf 29328244812)))) (.fork (.fork (leaf 30133551180) (leaf 32281034828)) (.fork (leaf 33354776652) (.fork (leaf 33891647564) (leaf 34160083020)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 11 0 (by decide))⟩,⟨(endpointC h 37 0 19 0 (by decide)),⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 35 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 47 1 (by decide))⟩,⟨(endpointC h 37 0 55 1 (by decide)),⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322407502) (leaf 18859278414)) (.fork (leaf 19933020238) (.fork (leaf 20738326606) (leaf 21543632974)))) (.fork (.fork (leaf 22080503886) (leaf 25301729358)) (.fork (leaf 26912342094) (.fork (leaf 29328261198) (leaf 30133567566))))) (.fork (.fork (.fork (leaf 30938873934) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 34160099406) (leaf 18322456660)))) (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 30133616724) (leaf 30938923092)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 35 0 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354842196) (leaf 34160148564)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 21543698518)))) (.fork (.fork (leaf 22080569430) (leaf 25301794902)) (.fork (leaf 26912407638) (.fork (leaf 30938939478) (leaf 34160164950))))) (.fork (.fork (.fork (leaf 18322751608) (leaf 18859622520)) (.fork (leaf 19933364344) (.fork (leaf 20336017528) (leaf 21543977080)))) (.fork (.fork (leaf 22080847992) (leaf 26912686200)) (.fork (leaf 30133911672) (.fork (leaf 30939218040) (leaf 32281395320)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 59 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩,⟨(endpointC h 59 0 19 0 (by decide)),⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 31 1 (by decide)),⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 18322784380) (.fork (leaf 18859655292) (leaf 19933397116)))) (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 21544009852) (.fork (leaf 22080880764) (leaf 22483533948))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 26241630332)) (.fork (leaf 26912718972) (.fork (leaf 28925984892) (leaf 29328638076)))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 2 1 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4342021)))) (.fork (.fork (leaf 4374789) (leaf 21441080778755)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))))) (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4210951)))) (.fork (.fork (leaf 4276487) (leaf 4342023)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 18143619719177)) (.fork (leaf 44535120011273) (leaf 57729259741193))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43433863536647)))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4342031) (.fork (leaf 18143082831881) (leaf 79716807745551)))) (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))))) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 46731190542357)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4325653) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 31339772583959) (.fork (leaf 48934106112023) (leaf 4342039)))))) (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427729395758477246472)))) (.fork (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85214231765019) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 18143888236565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33537319477275) (leaf 18144022454287)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870927) (leaf 18144022437905)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 713101823203226734181224775696)) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 713101823203087120943374598160) (leaf 4292897)))) (.fork (.fork (leaf 4325665) (leaf 4342049)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542))))) (.fork (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 732911281978543932467369508872)))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))))) (.fork (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))) (.fork (.fork (leaf 34637770711055) (leaf 96211495673871)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823)))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (.fork (leaf 99509359501333) (leaf 99513654485029)))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 4243765) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 34638307581975) (leaf 65425170161703)) (.fork (leaf 100609005248535) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)))) (.fork (.fork (leaf 35738356228151) (leaf 4210999)) (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 31339772813353)))))) (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 70926620696633) (leaf 35738222026797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 69823216672815) (leaf 70927023349823))))) (.fork (.fork (.fork (leaf 35738222010401) (leaf 70922862534689)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4342085)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 4391239) (.fork (leaf 48933166964745) (leaf 57729796874309)))) (.fork (.fork (leaf 57730333810761) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 827006209981051255051862458382)))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 69826438225999)))) (.fork (.fork (leaf 4211023) (leaf 44535523123217)) (.fork (leaf 831958574674898568059919368208) (.fork (leaf 4342097) (leaf 4391249))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 117105840791621)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044)))) (.fork (.fork (leaf 66528305946709) (leaf 4342101)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 4211031) (leaf 48934106603593)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 51133398278171))))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 861672762837928402911926779932)) (.fork (leaf 4342109) (.fork (leaf 4391261) (leaf 69825364451407)))) (.fork (.fork (leaf 69825364418639) (leaf 4366867)) (.fork (leaf 124802288115811) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328477483107)))) (.fork (.fork (leaf 57731273482279) (leaf 65427854876711)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 69826438094895)))) (.fork (.fork (leaf 4334095) (leaf 65428794531939)) (.fork (leaf 64329148555347) (.fork (leaf 64329148555315) (leaf 66528306159701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 64329148440629)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 64328208916533) (leaf 921101138278638931019851006004)) (.fork (leaf 4243829) (.fork (leaf 4325749) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440148023) (leaf 69826975031351)))) (.fork (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827243696219) (leaf 69827243696187))))) (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (leaf 137997233119291) (leaf 4268551)) (.fork (leaf 69827243728959) (.fork (leaf 4235779) (leaf 70927023808577)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 950815326183445870738781503552) (leaf 4325761)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 78624276406403) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 965653078595662189055595044870)) (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 970605443289509502063450554376)))) (.fork (.fork (leaf 970605443289509502063450570760) (leaf 970605443289509498214958530568)) (.fork (leaf 4424073) (.fork (leaf 4456841) (leaf 4473225))))) (.fork (.fork (.fork (leaf 4505993) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113811198713999) (leaf 985452865374135659451705769998)))) (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)))) (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4571541) (.fork (leaf 87421711769627) (leaf 120407060602907))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 121506840682651))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (leaf 4538781))) (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123705863938193)))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 1030024147065341137164166103072) (.fork (leaf 4538785) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 128105521160329) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4440491) (leaf 4506027))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 4555181) (.fork (leaf 4571565) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 131403384971407)) (.fork (leaf 131404458745999) (.fork (leaf 105015105675311) (leaf 131404458745903)))) (.fork (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)) (.fork (leaf 101717107974323) (.fork (leaf 4473267) (leaf 134702591025301)))) (.fork (.fork (leaf 134702591025205) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4571573) (.fork (leaf 105015642841255) (leaf 135802505322675))))) (.fork (.fork (.fork (leaf 105015642841143) (leaf 1084509830362486425114991837238)) (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 106115288719541)))) (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 136902151184567) (.fork (leaf 136902151184565) (leaf 1089462195056333739222426124344)))))) (.fork (.fork (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 1089445269836591205483652775992)) (.fork (leaf 4424121) (.fork (leaf 4456889) (leaf 4473273)))) (.fork (.fork (leaf 4522425) (leaf 105015911276699)) (.fork (leaf 105015911211163) (.fork (leaf 138001528610971) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 106115557187757) (leaf 139100906021037)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4555199) (leaf 106115691421857)) (.fork (leaf 106115691389089) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))))) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))))) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111747322053) (leaf 112713432342661)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4506053) (leaf 4538821)) (.fork (leaf 4587973) (.fork (leaf 128107668906181) (leaf 128107668906121))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 129207314784459) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 4407755) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (.fork (leaf 4587981) (leaf 131405532717255)))))) (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4407759)) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 4407763) (leaf 134704738771141))))) (.fork (.fork (.fork (leaf 134704738771093) (leaf 1158785629363639204299945443412)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 123709890961621) (leaf 4473301)))) (.fork (.fork (leaf 123710025179351) (leaf 136905775325399)) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 123709622509769))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 136904298930377))) (.fork (.fork (leaf 1168690358493065901385463300184) (leaf 4473305)) (.fork (leaf 4538841) (.fork (leaf 4587993) (leaf 122610379350171))))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 123709890978005) (leaf 123709890977997)) (.fork (leaf 139103322218715) (.fork (leaf 139103053766861) (leaf 123709890928845)))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 123709890961569)))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008962797667) (.fork (leaf 129207986053219) (leaf 133606032564323))))) (.fork (.fork (.fork (leaf 125909316690019) (leaf 125909316427875)) (.fork (leaf 129208120270947) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134705544192197)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4588009))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307900334283) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 132507192090831)))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)))))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 139104933028083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483601589) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4424181)) (.fork (leaf 4473333) (.fork (leaf 4522485) (leaf 136905775538359)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4407799) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775456441) (leaf 136905641238745)) (.fork (leaf 136905641238713) (.fork (leaf 136905641107641) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4555257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163771)))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 138005018534011) (.fork (leaf 1252872095844639916863203786938) (leaf 4588027))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033)))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 137998441078801) (.fork (leaf 138000454344751) (leaf 138000722780211)))))) (.fork (.fork (.fork (.fork (leaf 100617461096501) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 12885426187) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 10201751576) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))))) (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16644202616) (leaf 16912638076)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 11677319203)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12215148598) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166)))) (.fork (.fork (leaf 11677491246) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 136351656640566))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138550679928886) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856)))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14362001475)))) (.fork (.fork (leaf 16643981379) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 113263388508236) (leaf 116561923440716)))))) (.fork (.fork (.fork (.fork (leaf 117661435084876) (leaf 136353133035596)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 138552827412566) (leaf 138555109113976)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963)))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2482187) (.fork (leaf 2629643) (leaf 2629771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3088395) (leaf 3285003))) (.fork (.fork (leaf 3285131) (leaf 3514507)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523))))) (.fork (.fork (.fork (leaf 3776651) (leaf 3940491)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4137099)))) (.fork (.fork (leaf 4169867) (leaf 18858770448)) (.fork (leaf 19932512272) (.fork (leaf 20737818640) (leaf 21543125008)))))) (.fork (.fork (.fork (.fork (leaf 22079995920) (leaf 25301221392)) (.fork (leaf 28925100048) (.fork (leaf 30133059600) (leaf 30938365968)))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 34159591440) (leaf 2302099))))) (.fork (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2629779) (.fork (leaf 3088531) (leaf 3285139)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 4071571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4169875) (leaf 18321965080)) (.fork (leaf 19932577816) (.fork (leaf 20335231000) (leaf 21543190552)))) (.fork (.fork (leaf 22080061464) (leaf 22482714648)) (.fork (leaf 25301286936) (.fork (leaf 26911899672) (leaf 28790947864))))) (.fork (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 30133125144) (.fork (leaf 30938431512) (leaf 32280608792)))) (.fork (.fork (leaf 33354350616) (leaf 33891221528)) (.fork (leaf 34159656984) (.fork (leaf 2236451) (leaf 2236579)))))) (.fork (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2482211) (leaf 2482339)))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 3088419))))) (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3514531) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4169891) (leaf 18322145326)) (.fork (leaf 18859016238) (leaf 19932758062))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 30133305390))))) (.fork (.fork (.fork (leaf 30938611758) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 34159837230) (leaf 18322194484)))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22482944052)))))) (.fork (.fork (.fork (.fork (leaf 25301516340) (leaf 26912129076)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30938660916)))) (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 34159886388) (.fork (leaf 18322210870) (leaf 18859081782))))) (.fork (.fork (.fork (leaf 19932823606) (leaf 20335476790)) (.fork (leaf 21543436342) (.fork (leaf 22080307254) (leaf 25301532726)))) (.fork (.fork (leaf 26912145462) (leaf 29328064566)) (.fork (leaf 30133370934) (.fork (leaf 30938677302) (leaf 32280854582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 34159902774)) (.fork (leaf 17516986432) (.fork (leaf 18322292800) (leaf 18859163712)))) (.fork (.fork (leaf 19932905536) (leaf 21543518272)) (.fork (leaf 22080389184) (.fork (leaf 22885695552) (leaf 23019913280))))) (.fork (.fork (.fork (leaf 25301614656) (leaf 26912227392)) (.fork (leaf 30133452864) (.fork (leaf 30938759232) (leaf 32280936512)))) (.fork (.fork (leaf 33354678336) (leaf 34159984704)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))))) (.fork (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2482371) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2744387) (leaf 2793539))))) (.fork (.fork (.fork (leaf 3088451) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3793091) (.fork (leaf 3940419) (leaf 3940547)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4169795) (leaf 4169923))) (.fork (.fork (leaf 18322391116) (leaf 18859262028)) (.fork (leaf 19933003852) (.fork (leaf 20335657036) (leaf 20738310220))))) (.fork (.fork (.fork (leaf 21543616588) (leaf 22080487500)) (.fork (leaf 25301712972) (.fork (leaf 26912325708) (leaf 29328244812)))) (.fork (.fork (leaf 30133551180) (leaf 32281034828)) (.fork (leaf 33354776652) (.fork (leaf 33891647564) (leaf 34160083020)))))) (.fork (.fork (.fork (.fork (leaf 18322407502) (leaf 18859278414)) (.fork (leaf 19933020238) (.fork (leaf 20738326606) (leaf 21543632974)))) (.fork (.fork (leaf 22080503886) (leaf 25301729358)) (.fork (leaf 26912342094) (.fork (leaf 29328261198) (leaf 30133567566))))) (.fork (.fork (.fork (leaf 30938873934) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 34160099406) (leaf 18322456660)))) (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 30133616724) (leaf 30938923092))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354842196) (leaf 34160148564)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 21543698518)))) (.fork (.fork (leaf 22080569430) (leaf 25301794902)) (.fork (leaf 26912407638) (.fork (leaf 30938939478) (leaf 34160164950))))) (.fork (.fork (.fork (leaf 18322751608) (leaf 18859622520)) (.fork (leaf 19933364344) (.fork (leaf 20336017528) (leaf 21543977080)))) (.fork (.fork (leaf 22080847992) (leaf 26912686200)) (.fork (leaf 30133911672) (.fork (leaf 30939218040) (leaf 32281395320)))))) (.fork (.fork (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 18322784380) (.fork (leaf 18859655292) (leaf 19933397116)))) (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 21544009852) (.fork (leaf 22080880764) (leaf 22483533948))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 26241630332)) (.fork (leaf 26912718972) (.fork (leaf 28925984892) (leaf 29328638076)))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,186104251986542214890497126556064026634,36348613616830967308903856741552141,249914984625695158228834904699001540623,337644682622688423273183280481670402064,2765985240045063563453917433716852173705233,170161711646017024453073155569078505491,186104251986539797038821883895200616470,43974660955555465882030788471492631,22717804197570936019325552790081561,319035490642062546810317962949732339743,42512821916204311943080085215842336,180786690887057399296261342489443831842,180786690887057399296261375476134842406,4536095224758256227553485590567,32886730854116157514563312765433374896712696565803,36348613616830967308903856741552173,40161567950068951842328705229721648,334986226631124635566015799560618381361,2177945403340812686520137377560824216293428,1644360053834124851059899494347431228936246,36754123136655471211105567013670976,319035490681676629395759826850817249345,43567269502090665129625028923592771,186104251986542214742670987781759832134,196739373710084838569004015051107209287,22717804196366732980586532435136585,3169205089899514502266808701002,139864739915,334986226631124635566015735788138664012,140940972109,145237708878,143085244495,2439314167801031911181859215795346656301138,2765985240045113081054750979164899756609620,337644682622688424010962927453013413974,337644682622678749505226878858565652568,147387617369,233350872963422064103657562,146314006625,139865002082,136650199140,212692057483959033993285391561339703397,170159033773666788687159109982517727335,133428187241,129667797099,329668097554835392979022950897903210606,232140323415797669238149232,212692057929625910616795628322530791564,39674790119581311752153971198857430,90623896349364125225806625268993994627134919020759,212692057483959033993285395959386706200,51428099080026501982473547691840776869516028293624532980502810,3169281252668872079474821173531,1687921509493019135519189357513169085174047,25962752021863400093065534578921762,36348613611995264012430942070116645,200727545010068634460472869235045372268,1644360053834124851057981014944967000494445,7405904491031576252068858053379868078527604459535800242543,196739374185455023761037313553412002161,24016036828635119678110564402598260,265862476152207873676006382408867254645,20528264717921630841987060077302139,51427927392617901331214413898256947218447705610521379658305940,329669314608361220000863099292069925274,231610794641881915017312357248130022979467661209547085994611047676079218364845,265862476172014914599720371987679809966,43162096766047774152942870219264431,751328401830199965595201289394025873053751355124289974,2177966007916359039027399922791764577489335,43242750948432238402841872903016897,61873980822817709363727590869100337615408095113630253840601547,7552976174660364896222874202083469065088966986464011489741,231610794641881915620355491542314402752268227151283028748060339661841882190335]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 122626581544935789105630069579660960261668074803243647380786440977369010499844497970302662309659196123474091711549724592131625555129853004203473417233475134061794025566117596798882890800748381565086126702195318012456187119789464533463631326970363117843459208378154114456287238382562034621116392189932020751834793869961313445910551341825728246713182618719473242080966456684668849413985296835057225505891672066066564069132400445877683864677941192604152425748274809709220059376990211110771642700051684687596597266798022502608184398322907656535873822860263131235877325567984696369205761121910984918995618863302869405106659235647397975753202463465994493388703847132851504771449854235046667833455585517710449298695351479636859805769635486430446049568655474398520739853455271913529804234926921201694160946067005510567436691081103030715402741198656914267926981625349570902711571366696298455780540773082398887821046301567755399105572969022307512647424085418542656903258749958129734163479318577139390646765478696323085317606933980203683299157365517856446697817112745834203754794105308976793765280605095799153626263030388340117649785328315075971752891213674239170428881177329684218831809228157093878966593724137737593712325240775407730833285848431945916697609677685671507587740860344235189311247510045078066608048946427881665768338146838768532635096625147372727055074466381014558068561004857889876591690383131457394890275246280298075238275228371001069770111351861323883614930939795070723546414751186337301807681260967632801177127164295959616782314636446604439257900170272864645178544458070972374594734159032773478448180062336505659303292012102082579336482340546334726392712782660522953671058185608433970486442564640299230515321705907935587608580802292272486724596466816079194473271521445304525797433256770079866779683274297565762136560309315501171904286654805971821342559221802244091729144873018819768347540260696926164256118003187701767315177067630466477385481741639216744070078883977048585487417881361940297728591138565924587698653280373796121807358866041338243059868862211294793053776296615028629838024408714474058563314740394608506756659713165116293362898667557575830987564550597293937551676690294407289230168664624670247361836492739433956748309894621853159037394254717351317677504675738409292664989545534793037860270792038845321644725649943902027174155452226888854085295104552026537678516980484883064038895126158400530749113960168641833865554370787486862900968880649777794441051508824945471475251045116826087178789804167523663851069675078881957710185115120305236886478115529639965849048746848324954634561923551056271925384537646306704524010928064879864252007138507938204173234295057121394268409137227911364937810924218714653009146599888517052114878775747532398095410143860118212428097657368573332661603629291328823481781605658779157389766955748203147193081726038208055184270049466353155794102177441955170219786778473276489253869857399816449766717128809077826246731020622210488687475205587847708290183472101484015779403723167767537836549027699634151759779978363679092681179409690173736221903953647438039427973577962358265933117832709913882268319990087789656082920878186835228932596445300083109979843688189469666709562373737325728556899543099559251238)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [329669314608361220000863092695000158743,2765985240045063569498546531779002930958872,215853827746591126277664609510261383954707552841850230302676322591822707060145017752687129,24892342537271860152660759726666226796477361180529326338226498292628506403709979496986,23435340868102563214648390285448841641590397131086304530816733574554808492131704148508,231768171311704298826771687264248870581894748151037590566839944687477691900078806546027037,3723878398533908730527130325536,319035490681676628510171989515533554212,297767842154862020708585894520412967462,265865153460021175488120294289682469419,2911758290802637286683556647468,22717804197572706780649241734025773,148459852335,37321971159045143031472553543995953,36348613616838051020775339980755506,36348613602323857545603492869050932,2504627776457083889428273678758212391047738,2341300881777161219535163002771723456516667,149533594172,337644682622688421649509459045432300093,34887794776707811614253449079099967,25962752089563983807211123655053889,1481023850744702943302068360190755915174466,7405832655303098032860190200639126858159774909499028279875,4952060006904763897976056320580,41657524977320113908159717963498964063937754141263,3961659608259324773984574607954,24015016763624158979734246875468373,212692057483966287548203083734434746967,2994151870114689437375917725341031241281532714325007683709888584698607118704743000,93546855011629878284408193921779880592573043839582,329669314529129430118844100839923421792,258732558061622304208327265,329669314529127012267204871590434574946,44542568424457712653901311507501668,10527002642641606721080588510808866888495141481,319035490404372015081148708399950598762,914780032049367663205597321200357838721649,957920064979232636976704988630423006101575012922626676,305891440483350203073303157,127329380913594224664127692232473818811084526313353379666483822137509582688492467930796668,41945152189828673927506035142103677,27099339509208760423651869536490111,334986226591504507170974256626002563714,17841908446490968004815341972072654741430604420,24016036850396227171037260188619398,315254081778543412640134147704341618711554803972863897517570297387693333153930239069886417077429533188130109121663623,914780033428878521755695561808149865861771,914780033428878536263248119037070944768653,33330810537877370669644399373331141072300156967508140217193153036662352194895734936209,305741993383089884747231710163694391955,305741587804222453912633502745214980757,258732558926418998664630934,319035490404374433523083748017005662871,249061151540734055212946072,2373977959347879584934389398718513078211227,4476666848432088471460024291996,1377623211525679794949293250737304278667936,291386395854648575399826081,156866754083247740392089544685880349348,2674044785497858175912212894373,904031575804392245143645056591249485087655456158093991,24502874109260193320881697697501865,148460835498,2582558973801152903733137890304521065235191714798557669115056966592282214594278982396795330834645874288854651991304704724,2461084926501417490259390084888629520798423,38483127561228765602903632675178662914562101882674658725687118265180077410674872785654415366581115237702501667583,337644682622684794872194714952821248785,1644360053834124834132871930343378427253522,1897355629706391073465987414901340224043499017912810076352405323598556655444857644,421297581200433614086967764924793635677327109671467870228048515900,28272802080307851444723199372000199416724825207074431025289251501504205634,110356576607101797108096338200095887757124739273543,24015571422417713554258430401975114,766340221161406802422720044164348438604982659276608340,32663018106174776436338607353960302423046988536737884423233747931584123544530813490005,1481004570367263352856031381048371540399047,766340221072220163822841004010395671023521560833823721,580163888725465607655871722066117281544532527136908903457379114977586014351252088596329805712189997978613,3451269785194001221436314373208596405669494964338458564669332779701240,272040927094215050137441273,3451269785193829462189059341222582783020782224739269187875534839485439]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 82551538613103253713190843792614865337611824236269257733041863169412245107426131341489845772605844227232405387531401944896770524364211608523169951179180891269956614060970839373193803597878778724282521387807725498539197368726890799891145391548267038031703286138754753664663987314932469872580004761834094639201312301367699975264064865794484383195545213140363997447883137563716880207103596595839364972688276405493037533655471706862836974913379182285835506560254127835099004257348368203430279930118204066714002630346882694398172058175441236017907594086881346384246665334922118678885006412766796181030517302019933852017699651624099732516757489072788273624027731990233468895472725601220684874325960174741626641265764098379900445603858714807791655052008323911586947709260826524061067288515932000634765095523386671887983959617794388109652619352922161215103852401733740589772870999962502585351809473070516293307440094940638936195398869178524867898737134198038493798189320724862808502491537053130503245553452870062722982536595444184314723547313873923886105994860014864400778239372471646398007795227545586042615153166095500648701381587328427923839848269705409151159340632872493437244896765393525842181684941646040468766807166205737562797002436841383779672910939313360796323929336128234152394510970910858589376796321549116550067152523157919481248519880446854048267416146733290405717968629578219304774372303318945883397761217395741357737646083384496777101960663667572825820870300242160574069524783276607482857690130338035264590598073480693011007735657567245845899896071724257855153097247072130311365338097365223028356529203915159674289170951741565834098790538380291260505113023674495666310156427699985298520990014286407128565448726040315035854725734199836200478581332142080958406044331941452820251620136053149973603648360547611297722772417805206914355092977646870828627966094060574780916622351005300607430235938866175543241026486677610252874024452617964588748274391984545201032066039322783932045536006745215169508645476635848591286129142628584228935913111757398345306867716513759055729428687043451907063626098306153779426482501482753629003023964602672527419875188587354228859535783240495203012319895806676858980146665188640694625687568913110931526735565270910263144902645829968754533198693167122978049524758326415835372990470777195359070333467245410333324256515952134568104422331120322496963316888736199937597208360688448614620230541960853909722880678822069582806265543334876675653044629141194324528403004772824835093769367308154042302772191924121943591652181236473167929503018648537726651492668922520623266617347113101223719375683400351040067093582077766289110250052892931925458890701906126753366864178476904533917184277266765685407803521043256442684735469139865360760527522541234847454355299799688379904119001746966966581218464405916817615890207475895455050542280845774463877795922075458096102166941146079750073914877498750714444016940416834981581325568491589740355747616693156626470678832784279310235033899630997779882541970672774476509191597078147434783780028333719432315740171670300837953121008133069722109520)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24503517952928574582014416839185433,25962752089563983933327306921514011,289791419692923541869961864077247124556,11770763109537469230312011241689657960108303292576022664284,33087976926349154670602239646077947183875015032780539943507581896214508856919452849265,573444107586085859280252099708629082327804748879248738565634686680422334504966341369655335805338274337968,25962752096817538833002882751960245,42837340469862738669863241236419771,43486615319706200879726026239841470,33270102134995316771000939199842652081372740673941678023624939309627531133657441146050,33512935746523532904865871938195591944703041528823195463781415860844894169308092208323,45110475893359959425771834543510729,45434994447018386152554990564086986,138791064779,138791326924,138792375501,138790016207,138790802640,138792113361,41944676733798531495709248820712658,41944914447302065171209562179835091,139863954645,139865527510,139867100375,42269195287456958222492404841288920,145236661465,145238234330,145238627547,145238758620,145238889693,145239282910,145239807199,145240069344,32845143314820938401914533896625261345639555257745105336880199934227626123594432812257,32845143314820938536737306907725007320544714177899022503351105344997145821268801787106,146312172773,146312434918,44218049870799285927118155486926055,44217970584600067152969673089553640,140937827562,140938351851,140939400428,42593713841115384949275560861865197,142011307246,142012093679,142013142256,42918232394773811676058716882441457,42918707850803954107855503203833074,143085311219,143087146228,143086884085,143085049078,143084983545,143085573370,143086753019,143087277308,143087539453,43242988661935772078342186262140158,144159053055,144158790912,144159577346,147385390339,147386438916,147386569989,147385914630,147387487495,147383948552,147384341769,147385324810,147385521419,147387094284,148457952525,148461098254,148459656463,148459918609,148457690386,33573644149405586803509332111684080935630457822389657657349629587879715230546385999123,44867086978116139380684467528078612,44867007691916920606535985130706197,149531694358,149534315799,149532218648,149534053657,149533398299,33816477760933803072197037861136766773865917597425092263977011549866597963871406036252,150607009053,150606615838,150605436191,150605567264,34059311372462019071239197588389960662291059532152692537662582690314441301847688123682,34059311372462019206061970599489706637196218452306609704133488101083960999522057098531,42269848960903835281478738002482468,43243404621879115461828206064211237,43567923175537542188611362084787494,127616597381139409817474135336864093479,41945350216704183943947613135672616,42594387324021037397513925176825129,43243424431337890851080237217977642,42269611266746657269405941041075499,167498792781471224110734178093350720812,44217831937731452542039522345358637,19148456740462739700920832449975599,45110416416619516040888584421905712,19148456740462739700920826275927345,44217990394058842542234905365321010,44867027501375695995801217406473523,45516064608692549449367529447626036,25963197756440607443559670334100789,215853827746591126498749688356134009257285745421737705192288658922865286350397581403919670,37159692081219635016118158491751735,231768171311704299047721936757502843672199696778128789438056472447780322765004207736263992,2931508511770125558515583161657,2931520601028285667213412930874,3169281252668908119266956416315,3169281252668872081673844430140,2852329916837526664636671989053,4437086614293784211702045218110,4437086614293820249297304687936,3723878398533908730527935632705,3723878398533872701730916668738,3723878398533908756916214699331,4952064843050818288247934424388,3723869935610413541557664486725,4417277155518394959670354580806,2674044787859293618926168249671,216680227991626147812073671582868936008,3941811461496542637806823085385,3307908780684068547398021354826,3307908778618033211142551573835,3307908780684086572792720856396,4674761433972263605541853205837,2753282622960706511864854680910,2852329916837526664636671726927,2733473164185317259833700914512,4991683760158784831759117456721,4991683760158820860556136420690,4357848779192263241168394655059,4357781079346364821934611109204,4357848780225334956889704502613,3723878398533908756920509666646,2931567749578026538715247285591,2931509719957967308410813945176,3248480404358026903089242707289,3248480404358026903088705836378,3446574990340905884939637888347,3882421773158038008253802222940,3882421773158038008253802288477,4991683760158820886948710454622,4991683760158820886944415487327,4991683760158820886948711503200,4575694797429831507103957063009,4575714142308998702820923479394,215350837716757361802056450171237143907,4575714142308998702820921644388,4892646137688395506226247964005,4120096588261364548656664417638,4971874301383395579727426819431,3882421773158037992859834127720,4734189810298395324043813131625,4833217761362263787724288038250,3684259480983130226464554358123,4437086614293820240499064182124,4437086614293820249297305212269,4437086614293820249295157204334,3169281252668908119269104424303,3307908780684086572791647114608,2931567749577900431328611145073,2931567749578026538715785074034,2931567749578026538715784156531,2931567748397308810611199841652,3248480404358026903089244673397,3248461060364195340917863093622,3248480403177309174984658392439,3248480404357900795702069695864,24014927634359034497631122274653561,36348613611995264012428742509991290,36348613544294680262278551577204091,15543137318553982502945274930721901710337466590985519978818825944520212730528865719676,3307929330356966659838521578877,2931530272877618485211369182590,24015403004544226530929624579446143,40891873368057206489992163032307073,40891873368057206489992155247580546,25962752096817538851015082238055811,40891873363220765035519318435796356,116933601584033242607104381085009596091044570011013,30506011848043777960030392737830278,30506011848043777960030395153749383,4549711394572603867728902718383357571207632265,380174945595684516549026326257481155495175885068277132,26611551472501989515868194491078030,573440552802970936708374270351260879446634363228058247950506555686916930850107473944791418725236885427605,35374939035030261663501614721930647,354244615838900883189965544579389298073,2896650335649181557428597256690425469670810,1225160758461483943025321675605075791975842,24015403025096113002293316307948964,285803330275256584802972368094839117223,108163253709872121097190598311940256327146248869291,36347989610424589072672802137445804,904041075565377933207963107295520395877349276818806192,7239232804119049745371730425634590856876680098575943128531986326590906,272548676689881634988039705447258934588301636842056140269053643091418437037092077881824700,2177945404801433383701163428897497247126974,30506011840787713996911619969029567,305740289611161948329642283204863235521,305740289611161949215212099532488086979,372203474579307724337596985681841821125,3479275619725248328983523385117586881175983559,12163171762660447947238513916862617852124649401321390511561,319035490404367179230296328083927471562,329669314529127008725412001644814013899,163707363415856724000925370810305104239307542402510,212690516020836410021178806148493481427,212690516020761455292052988652118087124,2765985240045053665978232248736803737966037,11419359154224001082706686255523880129247581654,319035490681676628362688115515474318807,319035490404372015524014729752478750168,153396978021260406466462868911446144956618733710819954275275451009237017012061988043986718038525515226,26611719851690145441419647567271387,1341079759840499971006083916684386130050996685400184284,6277823168044891032439866699702019701214723330744806807012,5516526806482755459275999811045,3961659608259324773984574412262,273045999926291420525821314037469150108232376099547212235364591081247700567696608557569511,272548676778833482551568303880550892999707255751687895011578469371388209360730772223596009,36348613544293942338457013966607851,13470597561009150779875443102776468853170017772,110356576607101798487359663146507944383646524544495,110356576607101797108096341828201692331500465591792,319035490681676628067450122950411294193,2880193821469335973430541766318724724397554,6277859089929686935966989714178935508345702596899345536503,37240900967143111301280301044536824,170161711170590016205725073156292220410,25962752021863695313050305719440891,319035490681705644058098392512431396348,301049833526212150885619197,116928695452742717660801074684215352125059056276991]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 65462061868423184952221257828815046041750574773962920333529120327268227209922082982615716488851829186317102887405005482592758635827725366718739695786808375562590761650738579087131686662957236642166810957140297584347113511182462458498871776316470061814362748333471947630105634627629030218385733029090014752280039753247023288593387308791903623334105399858478756820537510042391580798136980880466521370860654434681463777796226098152093397067767540202850794755400067518251290293046881130380187649924254084644429608143854375509554083613128060359328919495127329131358627091043243758828253934282072235583992770837060048355243360913861944943105212284360405065307342810033720206373220074924649883132100005651795881934359555186751273616254106823348342782798119080436558678096397854440795581729329158771629391287109195361561433209538766069247186810051678847763428630659400959047954550627297899384647682238288587001188052915536661381670226360403989218077022698035696605214686179104609557487036141814876025762173287041588677343199175890160496215965509177549467779703561242025923273612959067855957032654776523234709546672033014075574259767847676294511033369061709018325084377508745803862658235274501795043699558428490516452613011058938098956501967581400544523607478575485073694463989983984154090952690060535974612963478348104128910985563940294597318070598400315538788775946929374558095943408760374068533884303435282963632926378355999214999570776640703184100720799488469169540324074568213972542131379738714785418148761486539933249090722464834454526442717849844549788553033719151811264824283936889402861162040841417148573347640144666114393018875050249389427030186397602245075948833649904947002303819064418646020327285373477078697388896332688619822279436398587430401416550572286741831384527546702136880376055436639288981900968467588637539083738594045119315886349846822335180832446995883445529823767799568674046487591700947591174331856276548575900026594564346788933385634359628919240714912363794652776789100131613329718133130046953586124439404456652498691245130435888495337313957106809035991028098363204438428916559723909321641191146229490194182890469204774398345285648610076706949872549638072374371020975055525597610162730850035962173033648186938511007151481178007568517869231768184703261799952381671501496578142821241936280619614280979895387912743074907628027576303447895799839847591847104821436638605317566337400795461850605010215866371019356147112927421755190595853632935747587328128648076771119863109373529542831949556539915108298894349662724330982666039472306760254043162864336774912482862546355371188632353381949674530815880695862453826792580038546959865569788882877108692661234652666534428651136183661944519010701345893899940158187285130639148174034563185530107699241212858824704703073629048378996636366544830535704011512600340311055294342686099398561712480888350776413346443738251127865874328939859758002989963168151016312655670084434295863447882311793454910384258637458231088637694985242091750772405030088134844123637721998518212141173507403612491256188085534034734540357522225006417421972510528858605339954770132187437170304843400953477552459718437626096738298676790917066579007607328236463922027321885009092757816979023405702631546404585507676121274495641304636686299130849733165202479190263595899441760245071978226040719299572110405718702438691135291925410846075050062200125251617069774630980722433464238495821807877526251043323882596585381355075764209955846270280198864143621119549964921168601600860254313177472883566047656543036276706030714350958196936781494479157122418766400662500227222457147759118874120649370039232124624089590774945437763087281407681110755553369466357742720921381072325732697769801643400270451386120046211514701955818417803757912968005902360624180731250570469716277804170383820900879816191247171108837800019325778128934600204679464191794922138133497580200660617632776163835089894401255914354171124374034629706946544445733657661397)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2765985240045113081055488848927848138675715,265862475865002155865607695309296113156,265862475865002153651944363268621473285,26611551471292768548348385963546120,337644682622694467902191211262225815057,305742967057593103798700479629672977940,37159860451945310204367207345002006,33512935746523532945305795755718210722366623078054245642445481255653066202586367170072,372204042546194121397460360335843202587,265862476172049973448723416401060566556,24014927625896553688260121381279261,180786690887019922300633359198328100384,24014927634359181999515117696554530,337644682622694464507720112110305154596,40891873368057206490011954241607208,8544983077828179229638366390355552408451014503028989651204674909954147989629093123680757169296938,353595011675925481313622101479824365099,38944762012252738467173283042203180,305741587804222453913786439643521488435,341258444614200906683808091031364788934652587824748085,2931567749430452586125570872887,168821191800840131848027118312841203506587338118714,24015403004543931401038843735184955,196739779833653141571135832632496231996,2994151870114689437375917725355997018047801160207413416396903322819883867944818237,2613538739339974468385291190233005659526724,36348613616830967308897256181634633,36348613616830967416983647238526539,24015571422418008684149211246237260,36348613544294680244259755021211213,337644682622688423272967090107370575438,5467043063247482092334091998799,30506011840789780518643240049317456,2901980534962489597410538748409165874566737,337644682622678750243096641806947718738,337644682622688421649509459045432301140,212690516020836418285482280756957943381,36348613544294532688325962169226839,329669314529129426577015202105607591512,36348613611995264138558121526695513,1742442458414731581779862038066639269795423,108163253709872121097190618865302575331717933471328,2931567749430542671314674816609,2931530272730134617810258925158,291386100670714598491166338,40891873363221060201438896298038915,2765985240045063563448456260643141984327300,180786690877146625427060645501893613189,180786690877146625427060665297129739910,37321971167507623768638601145194119,329669314529129426577015195501021632137,2931567750906282192812317611658,265862475864986437616253205729169938060,36348613611995263976402144514283171,21410109355330553280906654343747125453364663972,3248480403915305045320213468838,329669314529122173022097514330559354535,348928272010818129802198241841128773289,319035490404367178935148418506528134826,4640295501965291522571158028067421885306599552605935934728484103807142402203107013378327625898021639802285763456230790835,25962128096456822748526503732975284,25962128096456232452716146101065401,40891873363220765053538114991789789,110356576607101798487359663146360226311469650941741,341258444614200919313745958197302217302307576102360879,200727545178486508242608070025156171570,7405832655303098032860191580090586048660726147649689098035,329669314529127008725411999445253887810,14604840403260145936370633886406500,25962742118343085792008941171906407,1484762178059136712309389044516303180361157172960597873,6277679481606650928569505323159448295708119884822667859875,200732819238771281090624943554426345415,329669314647975300667699457731209992136,329669314647975300667699457731209992137,329669314647975300667699451126624032714,4575694797429831507103952902091,27098557110553226165562958680627148,15543211439967204007921221778715577866956083394042603358558646888485058829510280747002,110356576607101798487468609130603525259917163534331,38483182627596004523142909571964345438559898208080468625541972848502528508524111471116022931601570593267832166399]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 245709100529717197094846827683525066878624037455380819075483445521982428283427164820339150171163627588070264288692388363223589737599047473666377897656527266010850446745836703625573294513024441686608083825286795829895767940673912378324827170367969883589793592192996270054255830576111662160992336502950804928543014998792990590519170710295807892059368671017589399335024641602828401711686777958630747727670968888051857787291233414097361797168450193275132505637520667774902390092943502989565284691523324769951134272868618987920614900004664333421475614484822293079130073170881270625628051582011482180920405217027419729036166409397535969261988208027438693245508806083045026713829228612634846929079786120305964745750230069221521570054439920661090359852074584837290688891449378998963019033477064211013711037592060012075752980400245947237521716660521723209235234763527680590215205487560480210432687718435252641950434577445752923468245674222839688183178306511283973001460370511997820697694684802193552981108098499227817502847975332780084548021784766615635058646717933480907392110018672277845082901701924433328534743984230955728405099428653750401094812518454750409101814440203537089154933714434635383490270652104827290159529489615351572921392177402132358390922075174771201681506182602103015941750692923336414261956195543613120278936909792416763242050050966064639892763682637331583643350300998000284498234704049476261536820223323047891048158228357964844345400575944138298135614372922337159114742398236088401811784209218423165490384023576301156879658119481143927562248665439372879637127407335072853865369587938407163495369573735053920763230404200426364157694446165320732666414023117990536148844823743448260993957745733915600407695263876467342258683634968629553331132126969358451448029778671895186231977027368292892459774498609550010556313926598541577904838340749637769122012710573253518887724583083640858781893162220612391434220160151669994520111195384176412277839518555061661185210724013328658285083747440676035523935970047820122030426267341787078919072323486596953347458870293991696123734302787955713337189400113871154820837274931437375742255344523622707081704283358478239439689255034637146401127875681901876349592785937701541972233418760316429172446754220214055620566826778031504291198982199305860387009508688345465039962834643000347386117382047286770889822970959777938796314312864096205203138725244931283985064328533166645622104472322870728546531172380675255562345773052309600085032948870018574516196688092980740445366736699385850963542721025475977006104773489424442631960870488397226901932779821809311786111989297235002338068890868558291366174463974890257221114981403579739933130263645244294227653957493677968807979138525883122877364269345903135998912774627193277970551661360743071931143119156942481326329951850899167839647398362934072067207352077452380947445940378188352043855432176428024942453325759020775119430612826608980107840415879183524396398457473840356243447989272079204077483466692254693256385050995286697458313681738894267002080246738352154451303589512765320782024389596735683716894833112955697912644279118697967161144961510514477816935413163700420071682194037088781340405)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3114393154319847559569623827010099400595163079416817490049,1595459959802725429652189596414422045134519129371416802,319035490404372015081274842191508805968,573444107586085859280252099708629082327804748879248744551945393187800687467427776020893396033424251263346,3248480404358008888690196355446,88431287059663199562113333663126607758584455469444,573444107586085859280252099708629082327804748879248744551945616211599518909300133709695734211526741039602,135620225914813606509577052278562148693561734459380834236681779839344305626928666372812012837134473727]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3774907235969151838682911287707759884719397122706044166280235193167912703227588855850738700532625929968127525860950385035463839166022459929935305254953736306413739711277532151028103560112295737061340467683014277510053175663599032862743901030511811063985765894118924344611684118790624806153163866282251088274700583491697890386377938826814626471104463820314175923294719179302552573565698810240633347183706867866129512393788145309244609339041582448968141924821942963912089998781812681357376373287129796535706836927906930654311843942007574339899533258881304885626798916965678478687973211827998028647573299554977708537901544028139626397087242852180480244534393634835296825145688471428915038742435505802340875689065662749849085589622233901630529316312677617126209885369526652194016811020544288234931494567067332472853410845206118267960793900389312900285488581560301287927769229503339651730935479270239087500621801455870181615937025325852277110264274157668892623461184945960046303880382464876883777220546962463221502294988914119232859026044951300056666734851923682611249036097613948337988179629862738456913127389954275974136959597842872025817283667267185518743837820751963995215904976353352302306083615128300259009709956373334334152160520385652889580285679514724148448788914970191174385770412465988366595906340696880678488695937243684578716847636287970144616938737754397798009597150961204583397573995549505912188875778758538853971927507965193598062807919006360672716123640790569673468476932906003204467896125297812686366335073758386572710578889674851227071047720276053935003918580162745033343055230187724268758604722777082155666691084106697342418058227072193242724429857148456313483903883650532664987390406838892278335738114200862062647310258852974479800900559007419357931194427375351979362396083652297820901676091930553172586239821356473461827528175812833828218429158088777090792775274331745724620302666797484838775464156142798301795443427463098998425528616618025014217904437093408241050755531402603448742520814808135863128218767836799923287316522428232674879712810585127658811438561656625272624430565262544441210595749541663890169741087281855080992001969792976752151943144685478015456195079382771691416230029721641984153701929202826900703021235193448076150889877133979639682715416892539258853394716105530845048631161187754645337771867887115469634514948732467315270292823433422646359110892798317436141586778510451457959983945847293469337713795137828447940744970585679076079441302363144266983877825540659353244378594238155423925670423248871734659942101709009784558287043366070008421346090833155509073804912021989490940173427021836373137297207988794531045876549338281688188264014223269774051686233124536778444962139674850286130692032906068065928592934340545414504200701806373986392584)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [70000501414317121494171398890213511026343353134673919012688646629370201106840772008929766892147677705,5476929649892202222477537253898,156864157617870762744337563727712852491,44867176101329992963947236874852876,2814859607345103689718300023759741516880397,397739251164516792961964561,19148842992262549350840910433327634,2814859607507293618933214021940750292458003,26611551472501694385977413647637014,8438462950027488275032746026441240,1030085803425866628615685380635,11683460271360928952060639893887518,24015403025094932410672598896253472,1768274557446457557574935781856360320751219141089736406761760995915056465565486780966770088482,273045999926291420525726932832574951274011639006022724681251008344614786070371048751405603,32846217878980213229953418405478385211890588531496369926201601211653012997033671563812,138253991962742876746046859520825104934,19148843016445345784024781799430697,86177520170,354245183993966258135752028319805184556,289791500535351403848500148974770362926,289791500574969112473386972039515609648,269067414035013128492952026416811617914043236055974592879435574512973194636688270707431985,289791500535351403996074101564446775859,79197346356,66088858179353675268031404005543874539000007140844163016268346,180791640716103037802978328794078911036,615378959296248039395662399,329669314608361218967845431165408778817,2765985240045132897769147393483157471631940,25962128096455789640779783964760646,285803329829580036330057194135986018888,269415772397458143863466829732639541073837354066745930,24015403000916416018380015402785356,40891873363220765341772897511545421,186104251986539796595883853344057596495,36348613616830967308903856741554769,25962752096817538851017280993008211,212686865177196978851373818865549482580,200727545634048443732645679314963470934,1644359384108484352579628945579579699305047,1484762178059136712309388895961079581458626798981388896,40891873363221060201438898713959009,206045106109543777319787973784808135267,2824651058389641536402754457209255375856927539764295680007928828161859032137954794443816953217330888461167142901723011686,24015403000916416018380011912567399,26611551471292030570492455897832041,3169205089899388377286107470443,31804799165710647363615147497200237,24015571384941013092152927922166383,24014917728420868575359661779753584,904032306555553959085484315401121974477038676600953458,2824651058389641536402754457209255375856927539764295680007930636285926878756959536510194278532924071858271763986942892660,198364101602827953270110806157930816671858347970079531376495723327719551682027366918930355136601151635461661681193956128858191356099341425273,2824651058389641536402754457209255375856927539764295680007928828161859032503330203776542682768252096640273926612725111418,1041742300027648121659454734575142978405582151581571709,3723877189608053087101741963903,24016086405474498940258565040118401,573444107586085859280252099708629082327804748879248744555234351707517226965228703662500116773621689588354,372203474579310141894088338353777875588,24015403015424706445376282910923397,539746387497260025930386816404320520631783422925687570998591855241,2824651058389641536402754457209255375856927539764295680007928828161859032503330203782524208749278172701337193492712102538,36348613612002347742330019569375886,305742967166545125882749791263095397008,25962752021862366931282223063636627,212690516020836410021160769758677703316,344806037401079289111664362452301681623160100068883750000967874531476932678629175266421412200839620655048005043460760,24015571422416532836517127920327323,11240925983341441521007394059237973753093757597,1377018814961397298710094143134070100016189727008234142,196739779833647096794409754901029821088,24014927625896258540359344638302882,180786690570086717552731123186665790115,206045106139284562441307294615890336422,24015095995414188626730668753361575,25962742186043669632272908510730920,24015016763624011405781651561880234,353584951561122601090581810463697345196,25962752089563983933305310782462637,25963197680277837977869680838187695,186104251956814728986137381747525163696,30505942512518736502702754286443186,2824651058389641536402754457209255375856927539764295680007928828161859032503330203775878068770359638703785994285565975221,305741506674584039602324779197553580727,2824651058389641536402754457209255376221200208137543693621705538957859277408687732732323005104163485121855532448281107133,200732819070525075807874669437497318078,350936555684355638941192705867319155392,13470597561009150779882697690729843553583012545,27098557110553226165562959485934274,36348613611995264102518327780743875,24015403004542750683297541253536453,337644682622688419878622027969315347142,24014927634359919941346655232826056,354245183993957794326849152608494525130,180789044280397931634582743388680100556,2824651058389641536402754457209255375856927539764295680007928828161859032137954794443152988296170709705673369880916761295,24502874167286566609022247913331409,289791906767859638938543304787067804371,329669314529122173022097514330559355604,24014917721167018437698118224190165,25962752096817538760938691644267223,297767842749137313962191607116575709914,2504641069548526305335519576666831545834204,3049095516376232303599166139747339716336350,272548676689881634988039705447259130747730867675830010137473118330993940235699717382904544,11280538133259982205459231384879482356524236259778277808865,212690516010925636152086164764332399330,106266036593361150919302106088747426917494918754504456542460645,3307908780684068547398826662631,40891873368057206742191543141800681,2700651024622331155700554224772946803038954,351586159847331051444157930458828610283,289791500574969112473224703885473127149,4697651889600506613256546075706804076394963261215550965401553164824606517795729533235174562651521937009056494,186104251976621769614199040996070922991,2824651058389641536402754457209255375856927539764295680007928828161859032137954794443817764553339996117492801251118783217,227315350279731086245170045999448267507,354245183993957793293813470082250152693,180786690570106061398862620982075693814,346274602856122751956330644648507906807,359053624936848659371367162,41468604950067456088831,455767690506018993347861250,2703702151933648721566110948099,329669314529093158654852808441666738948,24015403004542750683273349849848581,25962752021862366931282220647488263,24015403000915973224453653729417992,196734181581586149084187201938106391388,40891873368057206688150538851949418,42090580737436436659138716119665732620014660652939910888790023746518180242288171884065444054034517680013684349876,7552976174660364912564403182263224806568370985550567709639,196739779833645886687998519554443844573,2931567749135250637747737107422,38483182632078228504833901432435444828978626726061505954824709566341537914039419088776273595420350739820358769634,206045106109574001498440136028421135331,30506011848043777960030392468413412,2613538739664294937128551407282350199938021,29081222336133588461830849463254439438925050927235502180925718801128018768683710323686,11419359164857825484790480996192992286027946986,21156353388898712421744934427508295828999822233805972762360298099811865549578429168016923869028532620283296443979726231542773,20528027078168917554628731442338807,28272963871259070341830959733027588255600188284774408237922186693379398655]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 134865450232873230307578558384939205697054191028848897881503457256575986881503539571544864489507783087740839976974503329182283998186208062980143464241999450279802064804202335256609634919240295538882882718764725162962544283944350085314896986474349510943644753927055391143380167994146234490422814803574345334937939476977339709476378153127144899403743515548196252394273185363169784246396617582194248717923298517079988159047504661547735178119851656412768940299765935149917285386139276643064611172128736360533625383646358229621720371525451299251519699222266119647348273993169463366183022035590303438649300612229608678071586608586353485177885539171638475073465909746096851213119355796352621011454735231044611417496672577583835125512220912670117495704026727076673106351573188969845370946923301094094480000518405250143394908402631747802061516790848716512902805972381040364501647061550818391429194706514079094305499322638152084863679119351233650416366202151244963719262385428061257268829004576602065089627110379417214950779113947445596011321629779595815968977324676815612987908733940926935156777427816555520475852095651523279176503973090438517190140425631069540054411694327548226501376801376359439176119307680304682683492555345974304572870062915794185195715622394392572938530988408404484510692415745172886935986703177295725433916208757270448254326655110078202192599146283715420877800727048163387383635063357852793932181443608218551885384471130732158730364492621733179486114585437430182865109325537147650407193205398794378103760524162700712544674325469572144405905447562336538478063991133248463306491292448372908763700070606802311559952779941444067302631505076685083775633950457938390915226126004597329816357051212094613938002229066778176321739901139306147069589221885048603240057640101052591833548111879521004598685881942889392923233581641003355674703436153240024064151390543105030481155422575001439287254989904395045817605930958965531205587898318001300416449401831421533590817139159688476962966836890923114400922537521797788295807650499546007729065278806422674293653257771338096905668243400205291139981457547816331386726733102611200318311059816147571857995146289016724937314353851705082359307786071672581729959809855206437271209654240940274956470673899462426278917103865419433200777789473752510478494397484276041854654867117592737213008164681341999594304352721010982893265242186380539240882226614608646296321210552380978725793932825229947851726651715436275103609203831123122465442669326132897506329642149844848047952303271349317489028641088230674040068120590859732926648975560922453266734273440400422515205825655679176877155504702670208049159501816005030701663690917677777588389710503970562654596000104647547322403134232934399757620686864607501399571582529480442502568086961566064762292531172635281433930841303872006429209628577708709882162554007895544654261843286356498709403970219728926575869414396089859715079531463767623520501202338736482638698490148187671249811461370837468178822150025625194936297891200784947718346339714905445068248434132800558248844885833591457363936823023295779475297662131538959360787987073896166515682095384269130184583759864466543030556722165252372584960343092558294206404718475499981284169792097550809877153663323560766308032409230042004171544006317197351828498608782645094974613532127908021256593518282276327366483337506449317106564491209)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [99639967481854775205973079605242282078402047852328574305967115,2814859607994071457883925199271443317234751,22068687851210498055109441380162624,2177954044864248418350395662832740449393730,30506001937269170889537466087021635,319035490404372015081148708399950601284,200391847905669839280187548890478491476187792975611243800264813395814799305946578903977205347711738351434803044921357581844323400,2931588303825807262225699216462,24015403025095965428340726094666832,36348613544294975410161736666750035,26286993318060046896767398479764564,180786690877146625427060645504041393238,2901971893439053865579837921443282954591358,3724019843740301400874963180675,112497825749077833014131803464053098886557636612058702289575089,976639172296054284840059112771351180097771518669912598249548029446093055289618376539359641145032370855090,976639172296062440941925442509749230828667041112159903699038063721591313304500065776704549778949385002164,329669314529122176121204561909292473525,40891873363218994328232227413597381,24015403025095670316473141196266695,36348613544294975410161705796279496,24014927624687332720740317417151693,24015571418791378817263514471898318,110356576607101798486824804139141376371162039459025,200732819238886146457214738907034754258,904041075565377933208449875214025093337189220350172372,116933333969600480352173641170382078465030152789205,40242836246230291289558373325348054,3169272790188170816862733475032,196734181581587359190634474882099354841,24015403025097441311990608369851610,329669314529127012267204871590434577627,30506011848043777960023795668065500,119857585710319015125355296985217002404918193134813,14274088619335996136739944808491782799710493920,3248500955949368384789242485986,329669314529127012267204875995997281507,13732644744760477662855890700261011295467402896518178839782,30506011840787713996911622384950503,957917871879097844684758795216991301447990069074074858,24015571384941455868053897580420332,265862475835275876673440246468148993262,11062503686205093260427672151650747025093369071,289792231296310772607553017854593473776,26611551471292030678585444024491249,319035490642062548138699726644004789490,24015403025097441221909818387504372,212690516010925636151978058582066207989,354244615838900884223001227105633672438,279013878852151660654644032458341666176438083590382352779199960609191192582764718112152845,153394308037465505328800570583287553009820241663668465917332585369809566331469405110090416809751092498,2824651058389641536402754457209255375856927539764295680007928828161859031407203975784347912641401116077804352141114055957,24015571384942784033627204668398870,25962762000337853134059480454012336,38944762012252738341072510657764838,212690516010925636151978054180261371368,70000501414317121494171398893637019858812209111418202346794784138911301566774383341997543924982455785,30506011848043777960030401059364330,25962128094038380849515685307489771,25962128094038233131441306458693101,10889512641901153159852133825867708435560477540816071260492069002092541405569518809031159035979245576895387272610001286125067757671034632647146053102,319035490681676628510171989515533557231,108524213413721979672592350405842613943800015461880,82974010016123580848242424925734997795468534279631647681802800661053588822781365157486071692820696548783148015102,2249015047254186242512168832522992292620428503665563544375694780743019864612746290253144563199]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 11380311765131372042566363783890331751929175565606374676555443353683858032589339780864632153720725823427304826691345658178185298193007416516225102912377902315707574101393718131903629021588345070555627735901869758088058131930517210681581474722722886569513385890938039131582463538912970920192593513703870781131014057298737913795976224360956798145429128501824634416498052100587322547113982378240883543818054848761486679139151789182993870294573784812931032344422055603597687884467443846832490830255187017466743856428638856302626403511810647916976880566564461760749641268251849351718526524099268855489605516287497455103522957209330607916958083276707059877639501372982919342128516926924147373285053316956543925470029219670405026270072552918080339817777604872716701486032668472087728330354479812572828711854860279670241405244752228325703220899629685516376558131333788834410469106242533142288833624857487858396670379002778905290813716705479453705835165135633307128936492574259504965252233449311215071622284786921839699646989542827035499945257574669224403875035343047642203125619203034597760463616164737565612334734090381897419285996075366548722759602080083401664058418328982736300938266896238515268727643515221714395563350594465860070051801973553906511544119098982272400258836481404961392339151835133618693473472410401002350037005995850607632787923533583807105354842718639437803855988187599120514559522428801392296977161193398629342787108866338558288564977715538968411611919693268158431124123538743123817159880876388326299026400770716935114914849458513638739006198340779655644168216005439992923959909964922449172576719087847351641488888783158321320411411462564971673529855395459382986426807663792886548156344061776830734936192839340422245363222117646890237692687944323966899075442905609880036647314308897238129386635848485721746994814046023069448724043841032833010152791842178185046897119296311802528526927233924283334897064562234520195549157811721982070336105232041430464600289128615537340429537731162665666964390961687163237489625883317476466155941675502566453970634458328549026376790399498390949635338233222668173763685696424901024970013471659000474586947996658057674482387049409676379969560049477633296971732510135360270334537544831866416920982430988692681887646563423633537586460484512819752499038546025613139300612897982249607317252684239789965827650651407262372540114120439748772295082330024614659068353098480907836159720781354177618492615920318920975483571682045701533014248713539423920883381702760471090598495324430629704643496793121325537654061896289244546332293054894392834677984937714663047335696622399960068971368018746643053055224995921444692682908027549883857086564277909983953831644364240773218988755090427792532168276417702252030885565055920798183344414744001716997454871825793985084293244969928472531549694669313270460790528816626934343324587169693522656016138287809303398770503044841177358329006163073148451425549391201180689350031466969316612701938479560919319354973445967225842189118049479240901039927196474833699974829890613454047500306637)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [274537969635520781556661234438841832595266055066292151704215210235355064200634416751746560,24544285404007221738984184543027858498655310357048207801604831650260061500647731151796994567864029075660532068781205024251403,197410885599160213933145639611781651984,30506011848043777960023795399171604,36348613616838051020773140957503000,2249015047982879778657220808063284735446845605930295995209750520794801935361174595717765045795,5568342037978089564783992917250907751244748574282050322261656235589524947559080787528629912554957286582926665978851991135,305741587804222453913786512211288923756,36348613616830967290882857672155039,359057019408000589192339363,150935252962367527054002575182258944298270382680473998724740637904814405985210575694298108259827228583,274537969635520781556661234439846217948703461445245531138815498998991075025142211383959465,2253109510370292636599603650299689185495355771636693579399504319897354815147439256967219519410,365738353192913856193187602505502976457108711556318518543315405402482472369737068402924023997601449066593575415947192,2824651058389641536402754457209255375856927539764295680007928828161859031407203975777701529194328293347531860052950491066,7347421434541890220331191976493739960040750874047224682007271756406724,150937255450213702907167767047767473612108667408004942992746556205975690927275928162966836812348432326,2613538739664532636123204107745871178768327,133427142601,200727544534682733232712518555480072138,42269383501496202284133504157655024,566442322255798234681034344349136412756424435869151024442182380810994772119884488082833737710129195577088714140131313,5003474877146578310796760598375248903735125432100657678852987368691340077464606349213780722656136804400154267645682753524,365738353192918338417469674830890351073215355639263181098588959580431460267160355107264950634150603396664692505157631]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 740707093870530524795526965300415049633020704343561984964347950153858399290548290618555552140049572170992594929967394880331049073316566083484599921797207074036490615875801759976842017897950200373422761037314900825284474516410677841061533577975911829325189872694703647010539420981661083614148747007867298930302177199137041805722847911598894799546978359050109804215003453672302393109336518437145201221930018189978693577431685067007622032230630648492180204093313895853503653714386294377474184038505141323307083027841134356916135993437549322417529386427595789593534035029854983023887783215815347745196544034065308234755958122561343187250039427949837497610508280981443547609358084850878567988619092437094156967930111806747050824419169402125644802483585897775078730526591819157876632499359362688597205753069016693032880442955106211806021962154413095508031024096067373991563612262509950833707044278898135306696848286446220454276648310611494388650213397532828848585268650575917885651305608449547731105491885541052295729257871914673681582904177808385896917530823849794181181577722872425974276861181709876251608886411156847512235776418665240358690986155628911639530953060156523155591670538051167123099300346417440437270119679751200034272550364831562026399653321933490949632042206680218883057323699870447980786821445724525440130075072593875825499265314159958045718731075486565717460789030940853949778551149080466698354795166140405488235074209439804517493298276562687436966737128108240987532968569277788917248772238573685566699008686307289764657122367030542938012516106316141790892076708484969784135346265963708071143440879428733657690924016237110352963694208016857219191343138765485618790787633035951048116612523873306110980446844729345656236072273181675665418731646307277080252250431479338802840487742478245624517286813654542699499159930132855849771390569193209908957751678823480155580034350293178783300163657298967086237934003768578305368539706575130184987259390385021200632478166905719340013236046655477508092605475059131824768931066562135158740724275336961555842727801545951890790907521465927633496854571147836872590016665592352574975228872467171975129006889029302333619343257389276525986359267028219921313284767635241309216999358876786501713967805683009894523710950712411217319772523608904681389861146259956838537931859147472841225266326843087784795381966173277005500408176100821541976288799781469731985146823050984940214994474015269768674261305208308618557913915686652647498118728123340896838767903928924009926678762851064649938826574956238362286797572669298669668306443522552356517968817616063766102490261303419102550288569232790414106096439827229093393646032274329559841665649117634452986642247046864695049283197325946860966313290124135228580088988882887776108676745570638351830756718853091244941638835025800526790561827682893793798778257283750061640516818645025048)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [44645795067494914357601278665880169808742108842683493786448847605033137239643598035554803544207837328694420021272,4536115777825355249546074103833,37159692092101738334143883918811162,19148456740462739592814643741040667,1426203646406363384273394835484,21905774902143333542426947486851101,21905774882800077508576728058011678,23853123972658047252902510973788191,36672854840491326993900825301065760,329668097554835392979022944293317255201,4437086614293694133112160034850,25963197755239945819331059543711779,24016086405474351366305971874013221,3169281252668745956693143199783,2931508511770089520916028694568,25963197755239945819309065552830505,5159836853209985630387390554154,2824651058389641536402754457209255375856927539764295680007928828161859032503330203776542682768252096640237897815706148907,2824651058389641536402754457209255375856927539764295680007928828161859032503330203776542682768246051273270061721450553388,2824651058389641536402754457209255375856927539764295680007928828161859028118691394748527863338577898220646789363364110381,2824651058389641536402754457209255375856927539764295680007928828161859032503330203774548840774574722830918216022304596014,2824651058389641536402754457209255375856927539764295680007928828161859032138356224202243366018338670491768221650762440751,25962752096817538851015081432752176,3723877189607836879129082044465,5199432795414176724581936767026,5120204632899912386988392816693,5397684562711358952885683888182,5159816296010221388152397013047,5318272621038750063339484913720,5278658539781617894542712938553,22068687852418981315028874801881146,305742966998171982208312261200453181500,24015571384941455814010702051975229,24015403025097441167866622859059262,24015571384942783979584009139953727,13247584645229733836846057142770467518093041728,275037782027623612866162554968223777526288546342369812399120535901827167754094920409292865,20446629978206936536954855724294210,15577564092362419610404890259660867,2824651058389641536402754457209255375856927539764295680007928828161859031407203975778366143192220751283983763583090663492,1742442458415038590910637794005344580051013,41657524977319446616675792362226858838780171886662,1377018814961397311337922372282001047773227418799972423,1377018815095212671564847581162046185396555404418621512,24461895496297587802757269151669737729026830197218169409212013353981298743401681995114404949671843060477881231054105542238281,14274088619335996136739946431877354068587585610,1676260544721728072396130372634798891452704143376293963,18423931273075751146759954074590969818766035732405078147722954794311758580463650922568384192487500,163706025371154781616953599482190788302644208738381,110356576607101798487359603907814437536325272084559,18724304444032671604876883143937543967532750845997267599819621856290034110835417925206785009393745,904032306555553959089378686600246694100966922827079762,13731926382360396385415947527518626607452636124319827107923,48552154674371923910741,43829788191502278697046,55635704398676391731287,330041766593454182076883032,44867007741484650152229848714682457,44867176101329992963947234995576922,44217970584600067152969677655875675,3169280052007283877461758484572,984800728847886252752229897879882612347094704056279133,14274088619337862673033919497624092194050941022,107872386159347065404812297706829627713147262336835170689196127,566442322017247500313862063973073960608715765698966788907285657203019581973497462886737663267997394808975529168117856,566442322255798234681034344349137141301702374405903795549525997614833233355611607353404644722133669021821360154976373,23139541470327943466211364513458220039019950405749110210624952960301949191277414188664778318387151542802396645658532067254392,24544285404007221885799452940163156538390448700905536928740322661438108606894207186494235026953865729306865025969623285211264,23139541470327943466211364513458220039019950405749110210624952960301949191277414188664778319036228281126501723666577061159041,25962762000337853007934499752779937,1210126700052217750532552450742104601817350466304676859296767702629352070172418785829848621228,32453915510864520709446045794803919,37159692092102476203906832300876063,44645795067494914357601278665880169808741225419151104594284055956282765780385684293606365734728776525593773711691,108524213413721982187621044777635611778373124202835,2996128589356387028315911576214653755991631963239026274167475988918057588190338756294004599947941074751178553386678198630,37159741609704047619117828265845095,365738353192918338417469674830890351073197261137576428090971683542882646905763334801604477016123165341689133697966552,2901985851874472745537396598698544805814745,24544285404007221738984184543027858498655310357048207801604831650260061500648462304045418445005646322165587463174066360394210,573444107586085859280252099708629082327804748879248744551945393187800687467437694048908062469708448899555,2996128589356350327856378532734760319627740319934757925871621418632581617052515525695097779276217044573956314799148212714,2906101740009416313844886595673815537084961375093777393977527463524931020124253743942429768881740278590543365537789721036378425369069,38096346330127431901632435536964682491511064372548617229386164988882195072933325693935129184809341680927287239897762186240498,920213943384463226383669678327823438952501872118463332362168259110428134772436534619971441132041881048100158322197962751071955161889535953163666282856423935]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 11798007836638688815130803679643626071013944433274148011464562512044663367249673822493456724254501255035685022536011103574818277950570601212918663443519590012393880654347563299991469142163208583920076889437522825603295263786601377829051734656969194417469556479334004935026410430609055538599870026079982123218470578372527646394701988932648909506428276073020327476952748782791396401448733047011718488403809718408189461876802974374313903649393125447498342891861533800326487087512694699965757981123309763881631672251501540704494865300287792221123841598215878271774870809881891436367376402787975452426351737035949663181735152418562093092773513997128559520415534085678413791623468411773152189450428735688566473881158079191014807753714718572720476110387481579442888722705942980806630566070026197800404458068989912171901026065539523669809818610368306208074814471556120253716115251113083709991102155652955051683394713624123031837097263249157981478118664636182307213315139027605634612160827632370183622848361615744914633094221313176508211099112137124956776436893504525481364175592531229115221434799721368889459775330002183067853294125750137918940803363478213513070392255991081278202352225913422323084845969326886279058576912412230512094752006463245225133316450841180098313849408639044614155723201358630945567090004036127465989573438835440648372147897338923997924918562920393542951574392955527714999585433363108549418624174457563466653147119277249008664424824893935635960356771418975172795486404914944265273379882597331619724932448593148304083683467210254260664109795675740903911534122498300433021722374420821521888523733587297302544817302031474833153344181395629575686360247278101699175544442241082878611436067687285229127996548635533360956504753968058904259622984480492279639645688933980763753414792285331517277193638890188877275080129302408847024585078807761758651167899073304857820618126583595327862065856339202026446528921510237250489092986638555766737345616840485953435079517412671569914004227070745349650796340092272796888796038599946927226526400685619298119908792262074879976657131952236740386637074739753531435038813846732546568081097097968991879191516242344713060016035215119334966244473048012644140995805295515213909422827276160777823800214063485237281049895332679354892847877959670404357262880480489086964236552338949363736982196000130714254224705037991395155227361633251218425717302575753459815132281747011931628389978171309327277399335498193954221567819059050843226515368590431864258721827181759526122845138029188378398607373307306375256959125328849970762369907160526999905342955687372018451469493561188786304937030004312967734401796678206057484491950109185384348615893703822373695344697264724942315136031565335468782392898907472555742834133668981254186496854390618666477643668692443837038389575747947694326950867197187722258471498873347238034601080505927862506140513519977712940745525478879029266825258849411095740248301488501071795666112443298276555426429719564455688813957220981036551134507533933608866652074483750609774635918447215730137274904899794095384725372526336027667552414153012106755052959654)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3169280043742926342063968494098,2824651058389641536402754457209255375856927539764295680007928828161859031407203975784347669173252871974145103611367105088,44645795067494914357601278665880169813266893747639387405491073548341955126270545077709708969772388209817238479572,2373971973440353332822661843203198518174422,5449926155700062787793124837143575416105944829249030770226891093595067365553428751254146963001523210782090008,981873342138933371906910622617085846730924689570505497,24989711405600417246976269611574044,816260258770534497741926819462458600064571386041279315919078171424,36348613582981044467807019990557473,388070205934956382462780196,25962128096456084878763556424655653,26611551472500956498200064340239142,38095932764207318017498448357699746305528660273472416024703902997536990715702535118896629819130165735789348026196055824638761,337644682622688421649509470040548582186,3061200655156341463226728193796791275176422246566578651952408053921299361148021005555671425303536447733408005019300214557477863269163,2955977975813993029123917578989432836999124611644913459858693071408117153754967739007068087522661299573322477419957133044052257776432,4697654129892361845431943840343633977681731745524393669669705003398969457012246603739426695345596233513280305,23139541470327943466211364513458220039019950405749110210624967772454312990778108649319509706930366760287499502845778607579956,42269383495449064068567368479187777,41945746405877330293529838219371399,1379938165240283688125204378728287195843971520395092879,2765985240045053665978232248747798854247329,1379938165284896078855795804203820217876887468315255762,69296098016288520771010459352873560975292385180153681359150642830983631612630944548659374025529332878030319756253,36348613602323857473539301761360862,25962752021863399894898354881602531,24015571384942783979584009139692516,79971636854623352713001715347197320913353979484736668820662692369493482728543724076916890599241680166765413377005,30506011840787713942842038577439731,69296098016288521004691079409739093676637271474961973542118174039222793907733595353331036217453700987751405560827,3765081150540690293202335066440205462267094203617049663693451967483806196532028415]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2098431851466249763474462352582234431767253336821022711022054118828427212482760632961293904393384583618311323305427599144782142128662079511820951708007591793822432050022458141427102900096376053438975592658871268405164179190108998849638307763401543164641179704214054983475659911967959538524647015541405023991211311590984236111076035514183399483208281271152523893250904849291344728662210363082226667503356001458786371999409026366189198693216204101282060962897199778902201426682911491055621485307857440067875782383628396337032202567074710791796643918345133930911372471008239609727019128002911125426890001005890470665537595069591852452663005065677183220852990089589351457519111313530521536086475699360477369616920518607254422038857284929431753119239836471091572206636412692912862819941984056960458601667985098066096515019436389617915920604765549583665164179081630683947281040477703475701829367768965521558505179538743623151066625358271196828925010591213211571049841551160855214008657182808196253072288923204183856348092293990987207228658067309217469242426404844157557049397760971786022383385411563359516309860046118210667498710136659465317352645267848377020197265740184756815676243547134372934047583252785820773235943927585421869989880083048985460027424419188563587018767876612632478655748645333086924358544689767719461232000942270983584933359500564534131279415391823631309276393320137336374174863409519314552439374127178302935426021326741665608380538827389869475106607880447046096267780165502608710893404795452708591653642185877492342785910455470758077421738660802690639317849704824856456278516008291649145858396852249014012975249348727584344975402371503418663894902225473333935448744068706376189682917199810092030292954747433853222396119978473512598128964214794792739314843251380936987732303773460970686437668461173979703665297147209632699451186813567208769505130565042845833850116553480020587263981207032247245294789821041581868671199913168538837666929303241332850282786687744388657309445027849484049976810490376396872449273182696342261479263668798073624637490403680225608705877216985024154839903856362986420747025518943215757967852515900963800408865057647640282303585591256929119843719683856073264635869906337237220239618340089035990454131950859432007629945495007055597589488423148757921135255296182766993580783023008549385541368180441101347516751799026638696114069139689486009019229460716572325511441057809817830453258405640512491353091484200698019931668295687545405913922039954500396725679142672917156601502149996354405835925027740889060731213335020585890430941358848209591014030705060639440526061803081914951190413507587886350775183104279754091581659635069383451493927767327600087142783161230143676400534631295681852899293938628800597103948568544203831901440164111874544426654440372646090411116516594663245879855688616425349640990503235493934433008453353462092081696233194390764)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2824651058389641536402754457209255375856927539764295680007930636285926878756558106757749554051458240014845606801524761656,30506011848043777960028198278014009,3179184781248341409571515671611,625545331550394435723434595491212304637526926051955168283038581303248357688437031459227317056515191667575550571029566,25962752089563983933311912147690559,4697654129345215359223825504614519750343025346890226183528287805860809871425131620615617682245528330487047232,373681720600139338772793968969334872458059356270334308099659186269689863421389282904745047034123101529957031862707545722348217410,10385623761770341198625959405954116,26044337276614420681155193211135045,2510173306324252993837931535666429714080844,43567457716127399983701145887614029,573444107586085859280252099708629082327827788755364470367352512956572804907493253999250103276217754035278,4697654129345215359223825504614516129189723439131208196983174801744208798679460463605562317850315125740905554,2177945404801116451703865372547618703942739,189559123724926512875203498094249738559651433723896710845439614650793567799437566192332343735927667029140364443390522272855991380,72151925796941502243179485251699184624480758766150692143827720544989189242849651313478179484390681019292458263637,72151925796942049122610275877208784528366237913945216260580633867640085670567817496405621902035603785000316675158,573444107586085859280252196089265962808560864555056305766697111655282198547403935280800308234888719475799,573444107586085859280252196079311214946095227957917092421893998743731391230078878511863951246814475297880,573444107652876201834954082073196954429690590111945541661132250028772192401794332031540262626407366108249,573444107586085859280252196083838208625561667894576415844414865974660168016202033841450733984517791523930,70000501414317122101270264480678294591410072855266243566300631292118813329769128186148923533489710171,573444107652876201835561180927023419929492067281900565713031704504948710224978988086387472728661872976988,69145791290990995444425532595407655426769330768696443639649868614828698852984585764922510275133601232653532636253,566442322255798234681034344349137141301723182784682038283048697873920919638104806746760183730934559925234307875054686,4697654129345215359223825868864942471083976792777888316421741646336367259167129518560240967159934502876324959,4697654129345215391817396501021475252436387137334310784429668520247206459932784028299639605815846249626182752,4697654129345215391817396500939956716987619369223340064335231852744224287056417870898954908411900344538342497,573444107586085859280252099708629082327821205130197141284193617537880483164310720533584575173971524297826,573444107586085859280252099708629303224162324586032876413835713236194630806970959236490162257691771249763,566442322255798234681034344349137141301728610538865037479709177763843201883785428777291385632373909499484678803006564,4697654129345215367372964784926114632196218552063229541688839279612113141211223658406527487986793969178748005,74556833401701907201527714163577386307639986786185328915305417669743221424896982139337633822312768553572762756198,76360514105272758267000454285160032165560089386549608293766595420198446390248712962877277374473707525437932020839,492563560637558586157710762827840233429265307085391288928942712053869687804947530385202588827076868475733473612637288,69145791290990995444425532595346947028409632225472033795650682558241420012931890656680092586826394146336910976105,69145791290990995444425532594982696606592412449132734495959937367097262621634249323780392390861243481884266177642,566442322255798234681034344349136716342908436160630773847417060119082373857289386121771111798409279114172290163647595,69145791290990995444425532595407655421340803590106406436025785999889878145511880709515725752489848779569539163244,69145791290991542590911740713318329365517028452102150127384015610208046848520563923802802488705146496441737389165,76360514105272758267000454285160032165560089386549608293766595420198446390248712962877277374473707525437932020846,625545331550394435723434595491212304637526926604094876026283684298028826670599067655316034830146116080577488474973295,679723090070432362416036203309989726063516487275439070118578886402798097884668324590889111382108858379482853770634352,4035080688742879937803966569085684102153338771345080684603321320381494672504744309434026583290165571804523723967279768689,9101175952356189843936488241801716484312218090587528900564295785934595301301783294308709922254126354981299314,9101175952356189843933504302383257764790812266202519135831058076510898377893706507636746909592481783739425907,9101175952356189843936488241801716484643744559691400060871660813415682464198349291498105866574556983992624244,11488815196835756445813191703462043131904850774867577030087425918589365492342736993612689137250058431261826988590669689603156903495720745193686803573,4697654129345215395891468453608918030703063856730376373901482646677759659604478066011259495768317675834549366,22478485501537694867259449205425448999191545796895384937308658089662075957558356030211956888306076098225436481049676197504119,566442322255802716904748979923504422043706283469694850151817916976873730188039524978502068334956174797949633652958328,38015338327116041384900280558598343380748915920316015020148788982962803696749660802706557538463987132017903528075998645036153,566442322255798235774826588876963280029878916085172902996939452938756778912723114737865072198881797497705920517481594,566442322255798234681034344349137141301723182784682038283048697873920919638104806746760183730934559925234307875054715,9101175952356189843933504302383257764790812266202519135831058076510898377893706507636746909592481783739425916,9101175952356189843931017564658420369645643293793144856223895212691413944320594231967442908880316357085865085,38015338327116041384900281378884114769250916000079194617574599493982674798027969861431379992440806198214519754081657593898110,72151925796942049122610275877208740056963100054000055343149081839822002574183359849160641334872633605125170111615,76360514105272758267000454285160032165560641526257351538869590200667428552284909051595051005398120527375835964544,72151925796941501976124067759055210269175758403720620275044419241979468266272789281838765058859177983368346313858,72151925796941502243179485251699184624480758766150692143827720544989189242849651313478179484390681019292458263684,72151925796942049122610275877208740056963100054000055343149081839822002574183359849160641334872633605125170111621,68034871147010605688006,39593719901079664444592429204677905,30506011840787713942824443169252626,24015095994204524811236907124827428,1032592326645382058188475062740943025725104917578308109507907664245384596987127380824132727335305844204928,4437010450491282843585693623681,212690516010925636151815924593944470914,24015403004543193477223899436590469,343610791872621557239770770623390918022,99752125782009489842670684273282452564096319595915,853705841891665061430812344716478786016800540768230828362608955574268170857187218543740193698163918748376302436840178054545064744138286362109325,116933333969616434252208668891460359412122296526222,23728934877907250036687133182407866278515844496,38096588416053502512594334460650531532858174900299852362286121541803489150746317137481509819129611797931990268687806642627994,5279133648366686291943709844893,23418292496182222813163315893399616259304301990,218001829662719371528591656635179574695,886073739766463936135585282934099888884527057478985129,20563339771272406970668288864258657263114364336,960911027232220818239393647272359377425656651473593780,348271771580987055188166378730661356981,1379907833460813408123287750759548678117379733241046455,4565910936123561205517355427256,772685701269665583938072840616350036976556863308571267026782082544560674633527558851991482724183618586848807126795411951180985247057832493234802901420975588,567673634949435562156117683018738997252609253780904274918501360205329567455146142055109663431530444467082648763868663,13787190449714584920792644994626047928681103383425383411622992265124390309335799585007020643293909659716230279371968283795974218463029392013432825343]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1933434788144471094509713113216146049502619537400097794540407830240604575411458331480697508906405177182338710034207105835594830029280982160997616138760204880228357668786443724054834719191214570635447580485215908550037366735529194502541824856128480958459781764988172832912755796756721462980960905854790117588882583717117426911479110581487443431624773493728748512602456183848361625786158811339097553352451502461123951371360065088447714857864517123642367888475436867379129522887247972573974219575788418948923550175667484013564429358528027272997661970350888270355022220751852271769133989508523637557175415667070348749633985513071754894150038040356060235020920061610524042018637229086465539752593880701624810359074733526261998737020411683113418569398156041145680426983709319141950805294985103451482900618142198595840048699527017647037513380620449082216377963594048680433632024553848099493690349883853962331841638122076780306655584109041713331889156008721140647969917327772599721473852190294553212210350303230939045593136149347059924464667737565628503084438917591676828968175878923145659296351723978374379273735587272275195381632415313040977181587670891545603794326732010869044100112558714412491237742178043898174691916897595529077268281062802816887833422092898618307166974745313749699127414042295655514512231190082900798206677531094807193108302563939721405683925758852545940395218646934131826597481257298902182886105327987559627287767740151565169574680337456569640857679727525951085382344261355733117969865698859548666284807044653621237114605796752668245897028597663635569993033119022103685779656036280851770690176667671316630588324840343129049948218643647656339748526503351427507642423258718209335371278118150404289264179072849939595874980896750514995932939290181745552542561662348139371981640768002949582081747169238199302353669777831059585397393962564888979824364141889764700820600497361754863870054179332036371570843945128885744763882080284694882644454098320548536245112276583281318509591754568969998453828601449081701415881660875434437215355753440855453059026090236593823326898766820098766168635466789868933214674197697925527629130019207708557301549493318546341102203349506082992428482301825518267431083778226107985369224160011264392209223824326826494001710482615393975621452032969301081344225297165841573132213735916345525946264842746793102810970224372026711892345825450514386639236912434005681489915860014936551737642275615409810479482941915630334892096399030076468684299517990455676143125227194421042454012916394509431028275734580084227193941300855389269112922609473558187268208265225706818607019420350366188074822009073211710697401801843656590200302008500808921715050436413452645854451773539437863996827402211461797342774000673703184880014774363822136578988191808221534985373520218559262467416567947521202197062681454250758979316657595276924809614622811869512143382893588509763226445359622552195757565177216861808116433705616195070354770270098742304656862374645150383372419289073512371938700884299898410535167481293840074247347392470844821700029967066239429211463508272087539181829671404425206623132490328671238918123332938779716)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [20944125964689999348585047341174109071875858533800913524965919135918781675836809366950648493756636594377715324523060176033178265657124354,201066786029627160485758439776484216820984302444938918310746902220082588034286994497290572567178761530952067722715733716338058798,7847263242607742227210763747446380634049648053007063197235,107068917050387563242925899095298320969759679980099353473820250,1595520254550901872460393870129360730479366339158976100,2341268975356205881830385299460412090525286,904032306555553959090758058831274533177857505946248813,2814859607345034342104000622520375800079983,9101175952356189843933504302383257764790812266202519135831058076510898377893706507636746909592481783739426416,11304204977922633099535396765268618297499187151652769605263,30506011848043777960028193713596092,40242836246231324307233082829154052,373681720600139338772793968969334872458059356270334308099659186269689863421389282904745047034123993995599719750638043448156989214,2510136089319881863863256093100890585671466,1379907833505447576929175803550928970303175498372589364,297767842630237041456377750940021696370,10986125392614847693334704937561936321242068738722968905589,8458996339878969820679987713973805266740059493029826362279722427991517728204153246599104482895554259284240281,51854375450434982580415452097765929110088901261499172600180242134476142835107777424182360859755152110671798362919501915175610741534152295408864546006526547221129114,12176773166749205293149606638955310836053288859,9927157977901968059944021431155321851012555100494444383583436567876603725111660607433565492206993638603368349,2994151870114689437375917725341031241281532717648077673172178266958124769405609923,160784627706615053042306989768226414787526609479621,567673634949435562156117683018738997208142376863499039227685807768437400766556948445579517794839355411600995667519461,567673634949435562156117683018740211509595219395832437667495641391318532190731897865522398996589955800338185582651381,3557550042089333667779902134927454986079389380803256950266599843405749068490713087]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3226483029022705794552501305087305914511267692796845894226676787331743139414333600875363574554509099298058882230805800820365635862522014747388035763939524293212652528604415044937100020994854167824029991268203564053209305344039578793781208595548741718545567115917363160945531797341362923602676376693460549821253045938804932299098687665758676904831647052016844260875818850735141666870427378966090914384230256525138340043467227821525686743533114885339431282413107509864966969597130455991565585053444681375762110028794942931730525531614558435645477251039459700903396628807308323233411184542138315968751299418994454057118493444360173438175666879915370722828209739613499135378973422174455315233936825058702982050456638591643159004414046062430644448585128580743832029019085729675334445012306907186001432065002541978246015197814997676949641675123376351272226129962307650869562753992152615700081935460901186326997342729982362407059605737568590048794191911164176371052577342095119748606388826123321055337680856397687810110322122416349730454692969645820776636878982444851461139826214026442391759748320006331865376877449551371312515850027651075871936662309405885855499616888533452198200185527459487927933197803522138825028599445729373606986775785347218312136490610753208457545302161172492771023965703373526322644755981055585352531320853076017412721020010510384180872105026592601094289325001825204296372389468593898061982005468711517452073959677645396157561687405616617726058529799119881829760855634285179372484296958536888260241919729363678449788064071525871310154590813194186385195838807469723034005835057426989450442711581371925152567950221311552189545378822247625387410650247728875270928172304837146120002345234052383834588978177031343132012827022671582108390911421273226184919398770797331410753491523014483078934952063711074512866870894061236328720994003089684959269983425014399833758608736605515445314148053243722581261285920479125729144785836065836560135352705325722535611806880177305155797044514855855005638956269610329623708075281835917934146184420583491139566330627257554376799861878657884287143834436508956276880002667030728236395646572490191427665221297388654631488970638098154855876926056311204535356746617306834545932019843487186380494007107284299185117575556066653784595834556975370131114896773141935711837199147673939477901074688840656005889691590151164547384350718536240400807883041510468056969019814955850201536589262295246413794494483479953585383228888697405554169210021182846825278815184700278551750962977506415156796548160814738222950912147892390491281527488155062840507996584891975074940255117335247725848452074170375331223202821947559587065516463996874883164016036973496355099589320460250627032975851001723782302175515013060374325297952174315635196970614970864491981104122683542878490735494388978588145279295394638821901977035955214508311422962824921680617652225308399637082147668)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [40891873363221060705883835736959100,34753566388147133282486391280027468435650274914403464480139401,14674832311350566073012578913120812144191973525,315254232085266466592862830961138308811828857332462849395156945525695922410147149704112716753042411825238458320922774,204715715834702798374653448307358869662,9101175952356189843933504302383257764790812266202519135831058076510898377893706507636746909592481783739426978,59460950016292130455031096337237048211141885675867758863165606,939067642380075331410564738983794231951376366210955934859868350647735973188302579280601312000786468918155163503847712590172187655325859178457255,42269215107799165185415462130985128,329669314529125799799033938462285244638,4991683760158784831759117428981,25962742118342052648240021454498039,116933333969617100732574493059120497116948065429826,76360514105272758267020824644923377026422000847842861532232917411478530725904399843165938104177162689786700474709,12177148849113675749581782675576498405100333409,2824651058389641536402754457209255376221200208135334838219799884224260856984144548149307845315922874622448004444475992445,42269215117469833962630544577702293,11062487347334487942603347811156493484757690804,2824651058389641536402754457209255375856927539764295680007928828161859032503330203776543494104261205034559419902781925814,38483182627596004222761582512387896248209683832869944283450053114430152751765388815144526718029675632250316761528,573443834179745262895913528434083683267962939811290982335435129707813270714436239394591897689619065776569,366309541181893057318070716,45434915210391619867114362443508157,156867321842132405853503949265734347199,4697654129345215359223825929573340829236528835506646027222412920465153610513189351211762686010615393366944192,38483182627596004523142909571964308403183856210228590425663124962521654612085543753660296158533240493436779473345,38483182627596004523142909572692853701930771741242431291980187888669172832404207680106316963897588639030514395586,38483182627596004523142909572692853707358525924241627952460077810951418513026238211308218403247162889401442347459,4697654129345215359223825868864942469537985611096802028036356333186313557818081108794074378803529076745284036,4697654129345215359223825504614520652318209271797502337291165189028922260176748209093878413652864624100485573,38483182627596004523142909572267894887184147689977995660342433050123392016983582691034384438616777577012802988486,38483182627596004523142909572692853681122392962999697769279928800982890339204814324567308163006685226082794318279,4697654129345215359223825929573335400709350245469442403139797981644446137808133944427240042258162309373471176,4697654129892361845431943840247279576934212241213133761369408299813149146491348231503976257555879181571697097,780531672905034328913897823191126750009609860483194925728307167997493485999511569962677976407977393663882063893317347908352995939855266538957258,38483182632078228237778483939973595685031456754054300061199290841479722767122439421990920985512461354356292299211,4620121676746945165150346714008590615646649869844911281483254684470700661758417758177938180358253281408836637155542542796,38483182627597098315387437398831581857664072232107145182735252724528447450712198784994784911135161110643156822477,38483182627596004523142909572692853701930771741242431291980187888669172832404207680106316963897588639030514395598,4620121676746945165151166999779979117646729633024508707293765704341801940067476483000392157177319478025062642814491404751,15543137328506963639735012373082287792295325576701500595371745006498626495445035395546,168818069609390746951877400189018272220539120789979,28927435165596362598508983470057478370883279412254832735660510,11630828274862150793788821852333818416147444341526746288422981519837769229539408845014062746734752990471778368442945617639093976533412327,315254232085266466592862830978049605998847862851912986745044862346336936622560596584237933162389410986585551987124713,4559600195229283245078098624058250349960678891313796386765797306740612225014994515766670462876202101652637034134458444266,305989589396015418111571576092227604170468164554415535264869469980567848443106896096558390302508227762365444812434995886344481259,37352244799318288343697702159695752462215352118458927644313837492546330030585364431033603472124225037514027926458179732482540,119218648961922182008530046526219429704781092867651587891723583387488232472666526212147798698771130861,10393127390716147330486396892840434752943598064,72151925796941501976124067759237357709906808794081148557617768980080178502744715946866717484928059319778438916597,52380593884679411143848419431435637216970742136299657591685693463319294237132837557883336194055868975266596634604406440610366579221850350957973320346104,173312846941672111107928882180865457964610372895598342617521297175859400055076725327235946649112909107709030333900961642730072575]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 102123718479066332929662494151533191985151857491678741439023903908325033423811842232787395272804798910522811788294258800631803073804260327772066089421987134227993828065385553384557812531341689760022724393641620239755428694009181755676150002453380893527444540977984787595976103569870667005491264556698549586734387276792866444070640639235725406281744579659122193196289181499850358542852889785551193846907974353930101044857855734066656966582566822829317651839514156601442242258952491976127484914704765658742106525038254670251148659848584691988206501651551458220650910739884748339823353886701627946152701642867068106150378027181674171702419209273911455215645679061082968759896308615471375023660855028338418042634658713509255839036253041787329325319558434160918705264047371392901687458776926414205404791224178409112431722140392212082904633389471920599961651742425947241275590461831956357336367873621290785351079601628954837133204733916123841803806718051302317579520954332519636648749808441815300859471846530956962643939817377376746558744970535094475310951190351386306371971205839078497504883654694067638004544067120597587660769915745889804210628159971406620764819313589917941748203572920888109273134754314041715835122719624049513848418110157713634551610762115227579448163741922463776323931724237030944185128461107393610240542728509028625773716952401074584796879551232931224891013113497075891396685789908007460397620170160623876662185796813528293109477556843625389345276940042707607113742455226928980878446271037067986943098856233888521536686048307488818614299726245324012837942153647180543042792426990135425684410910536522432357057961486999098803642191146834405676283636680015723434974494708747527250109989645454113450777076471963137163237374620128754893993005164831208708507691952209975280956566709504215486308566661704956771595982093648759172377870707020183821769122276831627979954479573068371093921270138245584244986026786247334488048629752378644070830354211165901086937377356007041423986793145449621280861848397762772463998647646072668262817015463015308402759724249240770386938046219364167961225576540875734320993193905994412846003797716882222951883372443695472061645334769237601535235980835610116402638457875936393327995728173956558026006743719859198893032325035633250676529971515557030173149607746124363143055146780595153397769161141896717049302921243554519902791782229617791072051786903902201764183827660340809656359699045699201661204469873351743988273112706030900181995357391280165371547929831326310485461788219769796968856176527311009632807566462188156939195487603934892433504370700355650133504080701299278596437665531178654442332145541735751210690083009246307166174245445054575885799128847846542529772949629063801718067086453217194124421208877983595024260116221627260575457997615431242128740927251997816128623028782478838548871418613312644289799408194534697259524373789875980525903693389851964677437782037750805894504747140104922729877459998848871014730473539538760984980091998059906161432292027759327968416257489146388436)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [24544285404007221738984184543027858498655310357048207801604831650260061491664976579454903846443063159735399346755694705617409,18323806876290442134101369362105684543005636404974397950996604288516232866760160212476324492913155,88431287059663199562053905286800548102070016780806,6394115464438041205821217349708315377914933576493399913373249418164218169427720954392821578887730647083452726861687994204440357209057843373636954642,196739779833645886687998519554444143126,1486468365370321746775119793369729260956183,319035490404372014933664860804813433391,250576191337165234797173398032475236914,3683346385255195442410039890849935159168872653100302495006877117219099294567803489,4697654129345215395891468453697858115371385859741575729560787530990269610298964977988032902323047913970838132,67492417312718216851991338254539313092038298362142778089260737697785831271354147136756170230607204680442507799201,315254232085266466592862830977551979205595039302794518144427318618037326093952996898341942875905174087550499312216776,3531181050487703394121015444720543665849542886553265744586,315254232085266466592862830968599796699801587419796840278677014086434119928318415708091067566641730311575292667341539,11630828274861489606672916303497714849508921179571192130773421307860585664009336468469011508722566124323428548345312643240189400436550375,95279745227665322857864530358253151582137905210731100992078980789735457536345344966462090226822552679429728738058439698299009671662487579405,2582561437929809257001257261404234640642638860462352891100794422989236939237900111840253463217983888279194369713631439670,6394115464438041189184522098276248155191367067071075058363581749758074940961349986979759036178117475915863102269035780285871418710398077580326579109,6151287805302129573966374543779846285687431547863013533459672409533062457320153438795617320638016449744411713474508892535350466884443700071827217868365905374182,36429743240743187044135517185518569,4784645232926332513880501415806586539642987643774702475430269929383115411809917886133653790982661615403684038750148184278712372509524839671460364991658797369476875716077793541230584226717577431329791]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 26311107173998830070416343392715625377840960501569010349242150012682395942321866509796939936096877421459648275903596952164135372561282411822552146470495276144147416634194960066835125295721648126388703544067721507313559996294203501938870050015581626447153666224200517091683732682425395341201642904472748848951977930990569758222440623981881748781716847537550381636077011048865383043010381514733275718460882563100740826509689570481400652772282537461715444942040188719266973864763113997957647319369226949760852921588690141283931714048837433899156683359460225610619644972190786606312624346745213618494296302850490027126331225016473686999187961004826938205486608106308687734170356644744790951312804371487442181189093551013251577318187888246197159989373875590682719258992655038959717579523764580133767836418976166913335697673280711485390407655323594082257552196093588763315974049143714843643423863199006063835027001132632728979681126828707689562216898065212895157162379994316181093754662837609338882862078254080564755058499301545912327109225384093606547952316065315981886329790120943379330988205011393047816634509606023696072290839349632587745222975722638766327264975515838665940104549849128331220425525802101192305650684599926194826822398687305759678136354904929234624171473341729702940929805924435086215720338138692025137567929193233992764686788590669574187169520466780442315502905134223176999384865167068036179159594398956500423082945947468210107064192286569458297214416214606823243632809537696212520465068280444072458518789393645797617613466955287260989988523089219221055056132031371010279938350650258807109805917297809847967330466319661072892683931977515319269989782627565269926744184197633065357199824319699592805023474062445593728021531145373202565549232302402411634500222303420913562884593004195671306901028631237155437479876675030982130497126138947345084606539647350404527857112070517571981621585633271969000489921324691831953268496267113442270093869137807771406166567473123427945074520497808820607759267286519332948551685944190665649674344542342520843369307102009945296288496941352473770557268820336002046522599774878782998969123293803791703792941925928695338028266538113387533186685719566889068739197384238392639361651407859386479089545237294538630269208616545124145398929905588688168526708368412171783816065934278650838984898385143773035102607907336410586612400964165802629959198044198511085424434807654750266835927013177729316476304953037179202423421889943161725435126235635454298365040690882613158723527813970265953986951680121377577186552794074238053396392715373878867235439596661657003994134235550672453528793409055957561118675779417054442006239033574555405960718441060290158673755102100089002905166203420501504157920841367554657208947516898524234517453788516257809888369567368099388682354535439840849943884375059806906438422876)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1350355419900505860609020726797786193079394,40292175185418392382626,22798458424696872999016818652261540,315254232085266466592862847274833525535563035643026542024592084577340381981761710120941436028053807630812220462574762,40891873363220765215667701577133228,72151925796941501976124067758994501866297459095506694493635707448671569820026142703721945357854566764806896987309,2582562669242502894328732311233645025786501999267535662259937850232906132869879582285344825779337436919605607451945184457,76360514105272758266988225106655172710901248150848908632053480027802690482376700162508555621197186216207088463050,38483182627596824909038690382999926351606702284521232069003850478833202869202548802328295406846463730284425751756,329669314529127012709926804134576008397,81921862941281195350642744338357182246386257802072252992704455221255699523756301845717090233573252816155457989838,8238820472743922967794527412884277674318651407291869137357692734793559932824944732151091310680414151948479696,1676351158447707021379429871965142916111817388424506582,16815703876996580739945405455302284090326232280,1481023850745009956058883831352976476482777,6277823172065448038727437396217503417069666704153783184606,136925088326930760595301629074065337568,4697654129345215359223825929573340827138397946082314635842247138332937872968052223671965173241208029331959010,573444107586085859280252188668617503730893835057277126532215218384196669849541458257861236622642164903140,625545331550394435723167540073719903496783148494731012303365006749116021693288485440111629235557583349372564044623077,315254232085266466592862851348906692557879191830541261393316968947195311828369521572664274857890628617805362656029928,45367548420900052624348863468070626577893637265355312170699601317147661851957460267631379584274108890527514581467282465205482,18724304444032671678996487003431502638654354838646797973361015544991356886223902872975993707212012,2582562669242502907767748144495833876505485849010896676340803736088750010483665980231918593827633051730067604621639134447,5449926155699996030046128967541800816994485264557020901407468642758424221862751699081761747731868378932030704,315254232085266466592862879869897888063605190025757031491627553731555970025813525224265195381770293475803354775006450,20445897042735962354718315838483699,196735561092470088985931060166139620596,30506001937269170889530869017259253,563979696868523579730266904342878165438914745337249613194069396019359365770187267801098795259069835321434511838915830,24989711411647997950219589423770873,315254232085266469053786980303887548397935919906095413992173590668236241885142083063208022902363919292388752031329530,25151990495518135063633940775218427,14767376950851242060328829962464509,5013511306611747645603279692852443357939311129783098595475134885567695469326759748872607889607789818693921915151094754562,20121933105565474863714454917917955,4463144883497037534299954691296581825839370084153337064711,5051644133873924429235392873572584734451756829772009975050,487104102533516025098789473090244214162340203759908027097378041107,40288013329350044790036,4242378717895723288404729677528263967084900921883658137021,2582562669242502894328732311372182371735329431693274009605493262657637810201401042113365519821044112381823993436069539285,2824651058389641536402754457209255375856927539764295680007928828161859032503820836515763217982593021998221200593439010262,2824651058389641536402754457209255375856927539764295680007928828161859032503731633534968933230750049911767215569404800471,13069553010992042246355860416995210182237063697913593572827,5449926155699995997446590699337485294916652972020332474782611841494796278483641857891778858800080317386436060,40891873363218994328232229829520861,36186334530542978556260243550875102,573444107586085859280252188668619933388252364465032347257267538343568680808538139342970571797729837690336,4697654129618955504836554087425564144793445902370132551232514595803361876617585066020576545060175628084555233,4697654129345215379595180642933012152667252185332392031916115896454504939490463019829669215302275002657779170,625545331550394435723434595491212304689401781257277232992255238394447883831675133914910084863108895124917919584202211,2582562669543299874091821800700859236075373817611830353171181438609175777121223566829454417391258868868219151727951195621,38483182627597918534421453244161139520622932297913530128618546525724211372776385369832744806544949524516504186351,21156353386435636114294386900494102657504379185648565518681120755901082812632124990659840928614942608179231359933896489807345,111512281117184752783109909727176840258087957573433486316311751524121092856351981078066894179167480248794913964181242181708844910311492886252893889474047]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 34598128455258712718751585858240142892517597162340761916271336338799159742562000217225284369789951042398366400783101201153751536604100563664734661259790293948272871699075098835523024817306378975168362862705933597928122579984229572166305213821044997779022317370463897033556110265949352358459110866172668130881678413509378485496925106987519052419141396228878212927914181466531739188285323255861779356877920598663353610083801047090553752364832516826961908756721278479559665375735897467334127989866599866976153299331860918463248462657556370292387443481046568457739268427317303942061794451987123360387296607421620742543492184602712791323933659623825383461503006503793184764402458426722328178478767817166730802640350268985929571153195670790624438555271459586801531356721836865203380955069176832762843238228561486838093009536352348706758018477943174380283769541106258622183666241700048500067995170733701859175040141169809941997443313372625303494741161602078540808531287122505714856669559449975987767134326194969193597058436584962512524142089003255864961094384884767164338362027035391783219409912712038110972811392273505414802032626312914934352827527312230809669949551842589987554666127157716869893572000037954419058648023143833686179974745232294504923436602989479854752557184962379463349389888392335607235742263454065010417047663623627487971200976332007882329436311269923297287510884187096741926007527366031300137210034671933363621601026247851620792870681136681658906238737941393827348575078339321303550009644914410548498713319956540455077490875210801486801130907330158309148210544401726179388052116909864470472628164465604571599885550420768523838073185780223715582441720226967539740383556640345035487717273120288857856053281208678090205754881723609746301501345489710239433155878953484473719866754942765414601302411585637708442421962041575936133330721180933591372332628659780717482608368965314728176037127210208736456521758465282690588246638939545556705771322256065706401023712317787419206203058271520555630771986134493437206566843300165432257351918430696099797005071305044053745770823746383487084059552425373356272571855638868885909179335270824575940107305770599487981650135184910022098151334716185415841358534813623237319110811029336657644054932066481213031575455992493074991086291818851666051732069196938205361189944805562794451869501970984656328974742720326629867559059105706695682827889446378708126183931888937470326103746042042252233758199462601755453607437989185086625045896693891293030348124419512587462605000390375446791740283379373054458550475891830804603972116730556523322666360618185563009541782955533256653734713173964660166356527402519325191855461429074481045188016957722691313145922348490210392548312671744779006596315548771891860424830538248740272138648934156638935265723535122956117083560800945902690543802308337614835084831197248185146331780585675953018178892596938644587543395112389769078166584479312724486471675942885333391617524047596717650779842693269187192804704738282571940)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [76360514105272758267020824644923377026422000847842861532232917411478530725904399843165938104177162689786700475928,72151925796941501976124067759237357716239299102188426643864906178836594895877657451012490557020778545598768983615,44715231907040337178176,3733735970368301969457898139202,1607519175187752042356017750890372275400455142766653011,22578847652274600580490056773968320940953793396152739700244089776937419780116088891150916567853946789304294566180683511492014451374272094,1350361405726516244266996613598391375769187,17201266103293869729780190409174639,38483182627596004389643719826907265200140839490097769532210845189237710754965960214434480767035797373711781310077,11084312856437897085170590507099262894285920541019777674885,190364379786527528689797573576860951731489330015878,37159741618167118958475365855637134,39667978249091662882280069648899292773950127783071025308313895596611455289990425350654750445065463383654328431692369295945360,319035490404372015228848794768568758115,3248592836820578433420333690797,552897882625787632451913560930729819517297991775678274025390058501146978530620297447397759870521759900721272028508083,4697654129345215359223825504614508892184146106868994223796611758749967969305418861070309851751314631170305973,72151925796942049122610275877208732646269388865763548234606041283795899964904341248164542809587257098684873158583,38483182627596004222761576046275130165225530676116634031964216502980454009756555182546649809151110074794810388456,30506011848043777960028189687066601,297767842709465203822978041957615841258,9101175952356189843933504302383257766668087272529552486013311671050249300960408148067092052596688372612837355,3061352285695512774400509815047145958494025261470105102823673523641233772704921551879729561932147202044266936618185313259714722770928,38483182627596004389643719826907280021528261866570783749296926301289915973523997416426680235458189615850724634609,38483182627596004389643719827150306311092968894584901309768920621298884669659999131548559291482217189813036101618,8825956118437381262540205794947007331895224467502325400982547415784467632763088330668344683219266701352873972,9339699808419157281141029675494674806633655025076020372699767315807138357006908927676028839115934855141109749,163707363415893943764100342857590378020980091432953,38483182627596004389643719826907361537349833542839296389777075776816296115385858516983120529074249519536950849530,4697654129345215379595180642933027531304104016387989688804608925198980229533119653983687104552992973437120507,343907098730032810413445324105696713798336880270111581445554183604658363074097501786083017999439391645382430343103723560631382015]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 53813015406416201303226244673487206249744399776776500863945359811044162195195578597103691222651571272012135642103864163227949072486968265300435837291901366814155313956219385125390422643322370011155622632045102055327737264196128718164057576588217760566263271989317525291129642122845316749393121509740418773283509253137041737803900647770740813408585777794370967461080781808006626655243128205083505204562235657839513734254149089546693553788477537192437641662445804166610349819011149393386232578671086870518059069316393339032084033573026462268336598251243008206278561195719450822902747794146959064930368288855001702971467195801308536424198759401754531600312957444502133682434516623815920005643962078361714042755369225663091598104331794981214680031615350848705354304328910690165732930441188807131672140133583030361944903319596644221483530305273744879161012901864577444549758345348041708178380848083210950750984824322424109863056448400090068861548150536982273835544408380846225832809571866423008683700167414866492302665741961647261826659120450624189076753977130571191361859897502675258048936929508265786320842585129363287097238397841337082104158783739650830987517898746292219262915589525114467348739165675430236883389306299955202599501165653402746223477389054358790330330277805073546158808827809101529487992583501822285355746629877697417831911468567359906213640390743090733294549671824218674983914993265584385736235491587695355258215184647794358847883328192168188001813698447827370705529567690581500799374296735093558341792156173465306992338236704319663045368136110605237788885899007191593874353569919319768903231107384747328383265691787184895470894438626620977351187239443531873207779563748846390123688752839361554830272159484367388238107170970448900519309095519881587861389726762452792061694952435522139790182986356264237303615866556162946970362820887642935391487830288141945701168789063828166085552144623278017705187877049714631658944800814240375713330945929834202527186399441774986349830026703105952670062580364769269294196497192840240409480509402674166395560302273643376643997215501066235636905073653216851452849053028541669575429337249386279741123897921772531406411734021211974057515461563587256030859411859125225626835593577774108836481281685005919242504825803443395237676963009194246916868286907715035085242940291768249868205380782738278144316347369683562901606478121594953415780819963307106932994538158518457138398181357519265730020415712567531601065694661141592804756965534646941403706259988339376810884832667058007067016250875632409648998447325092324458173898669665267722479471735112607346167921748196688087999886217929811085801077688949569154736586781663470682074058355539625478956609569185120806321160398332708976521634979998367407003306309220519879680666830331998768298744244876439458885981838912382887939762271612483762109268484727402604592941258534999304269081922192393396693559540054706948287804385848882759269627386961051827100458725)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2824651058389641536402754457209255375856927539764295680007928828161859031407203975778365494115488472103061661870775709705,315254232085266466592862879869897888241461839094274707662232586704900596488436221670851390756736889297154051810635789,315254232085282148633813662838356515985944726960465111063290451482418650709416178703213626657306376574159854183231503,4697654129618955504836554087425564146670720908697165901414768190342712799684286706450921688064382216957964348,6007900388690121205040972529573440876828235004202002264146,38483182627597918534401081888719034420205074062781233716169981326969950506780130126887842302650866467606810964130,2824651058389641536402754457209255375856927539764295680007928828161859032137954794443152339219438430524805311364130255051,38483182627596004222761576045485935765429844558190639446507268873005368137117322117057444405966687024240608260431,70000501414317121494171398890213511026344960170806872450306933101747382878100762568718965349082575260,1604455506439341686837910283606897131765587923008369054,42269215117471162128203851665420703,30506001937269170889537469308252576,38483182627596004222761576046275130170653616250801655670896223063391926963305485884194737583940969786904213041569,850780496270947030184693009000118460968403774504092543313112052132,4519252540884175298364451413852545614816822153330862539020656077687667888151480525118903834820582357477251902190108389850,30506001937267399659799836700094941,16815703850408126591699666562095602023713059297,4519252540884175298364451413852545614816829580308167667940578146122494849153547449190914199888383413911646737703836430834,20446451664059604868956127637320181,4697654129345449039843882066494039039635238702519331258538172770082578367762192323901030682571966639115448823,21156353386434583710340976188419634812314919394381636767383768711335430186723543519157617117673544421949709477215831603655160,147218181472264824297627742069740927661403897480269988528037910264368932509159889741918719]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 947383303330820963818399875834157126756263507239923344036387637465186356367674230673620358648178544582630371107082854683722843689437430902827588303874929257627198285730027409829527296298864951818261675416487844283554704325893451084394389281771075672975367242172792935420928788333709865356180473924161441633400763658077101658637545116553007112978654859099063168880721583173772809656788330823005660633914176514762511817512884780291323461773628254927809190180068032752895039587151413619730869503947435388947268607751531091941340947635527700902087528762849269186326461034364009074872651069631917527518898155751425765333142132974800344924957295541616723824563675065914757714491555154940168710769352007444580171534710424191308623384407205429012297923867475913198425724580351129993571800842861801009403549491862468770537718094140349118338551888048354771198330910235192284613420768002734766815205422139248812045845317704049519229317657043726671633696742138728894645590527132596716335749060556441523236869259560161033191859227409570307752422147074400737237410819479371561473221925280254075922467791947221667319866066383800097236783190680836549534654991917595933070962107894669090692776684597820496130099321235146120696697547979800474867760138500388157487294612412553337362303633084765162844983269593996744364922631091370892830870694006706010168048060373200309011201896035979638701937206431063580991797872137652101244695496850145423291564485156040750902873013945758584964965956209341309176037782373195587360051946731602971183740064733663966167850926448604597499732375961585251083686780310236409565157520867481153709416340394374945362735760764234122936851149455681368412166816837454732176904728371038683924920015830635585568333439849692620269762241152603733685841468849951269866393215204378369823337893226809749866334580964941372962936264704372208572552937674375304621600702459450662921693485515704487103492012039218689757484844816342181207529544450389574871062478618280243822637544820573014840494748553688013655768941135790348242893124874183845828798650541878809143805649856952594486703829945399806442474832358599502122151403454453512208972371630233063840477663433914336266971316119639247359421871471143873731299640881703281672516671662331323695813206145061058823361633764375844285747548298715628215099442154631118424076728179944741248746233568079848522586621480737200222677108675829345634840272605334886175252308863173095169067046609615928400938573849686704495267967357338186734835803500442603521070615140994858701561553805825036209087424195185087438249952972255301341996728417664039040029822671950307364183273970944981381791016676142559839845874881891629248137787585441378122522336492402980728771043703152428616504560856277065181577648045428530788376826510596596504654741792020433894213727391371814292997061028828971684484021403517780540200089062859660004881112817147048437158055751853807372380)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2941604261325332625176505397909,38944762012252443229196128323908321,319035490642062547105465872527131685602,27098557074284270877397169534644963,1862167349491557058520433016827489010103013,227315350279694818322863526147483546342,3248480404210434936088977519336,30506001937269170889504483959419625,2204200255774827548614263027386213897892652438175016590985354166320525479538329816632372015850,4697654129345215359223825200961319600247257162611893802730006897336481202362860740054545645843880378886107897,108163253709872121097180694791625973284947055883003,289791500822561956476607513468725768956,22068687843956943137421666868933375,555406625929409567760572181243700776645390,665274188928222171636490352483129982273643040664465838775842570851201561517705861602800103561118458426129,47371563053654512612114,117293223019939310667490138593108784160215018877719,8825956118437381295137257325426472792521893630028942468361726288778785808594388413904114839318768738570973983,1742442458415276322546730273846432054686504,70000501414317121494171398892643168384874367926027597502626892473758341874781847678054140436755362602,4697654129618955504836554087425564144683017960821483530633558502006929469378367322465850360177575240503767851,6154885262410789754812506545413178521960051613177848869684,9101175952356189843933504302383257764680384324653870115232101982714465970654488764082020724709881396158640949,170160737931838063761898875665986892600,38483182627596004222761576045485920927758828241055602632317161947156976231391623502206469326108777260450014409530,14274088619338024991769347297057752874228429635,4697654129892361845431943840247279577376166651866658278553391290012882442934845198874674763630024443685876551,388071239078751689385292618,2824651058389641536402754457209255375856927539764295680007928828161859032503731633534969176619665293731812302935614927693,2052652361666616801837239256099342342271826,315254232085266469873805737014622027464928246085894069090777864806232129135017372009051232036014420944796111165567827,49585597025128604078393476271136091653389449299006651722812397352985604951,23139541470327943466211364513458220039019950405749110210624952960301949191277414188664778319198487557955715123108942591406937,563979696868528061953981539917245506889290777193627059435478990225753824778254566022893515496257113648783070245008218,353584464723875827563219733036420641628,886073373097388156661730417064471518078129392715051869,3179084428597937832759425872734,12177252340817508617384373940791677836912243552,447606166977493778865904774844036875926437226553291232565182706533,92083167579989791896280010764055662999913495802734,167497332031996843532411393868174734192,44217970634167796698663536673534834,9101175952356189843933504302383257764459285797098647975523693049029811214997140510447350965272051154728104820,14318020388176185384215104365935133688061866870,36348613582981044467807019185255288,36348613602323857455524903251882873,34888131550802225155689387042222970,25962128094038233131441308874847099,25962752089563983933305315077927805,886037200932087470627067274175925021106451420717101952,10794834846150292915297037800674564365531329409,2285681694828206983017197649406438472599212749755525819163747047621382702242964463429509198722,13203522181380874157370691610346478247218819971,4549891071638355204385110300131858758770996101,178648693148038027500802098591002206815558340143214662432241458732680822158834339435992221921947817802307936250980601465675061465293242086280,4697654129345215359223825200813089442429376502818805715396479809187981123299153619645871171257253757766972297,53119291154685372737560071272621928685044417092757889639055609755570844554,4697654129345215359223825200961319600909865264987825110853083797877459635702981696961423491066843266575086475,2060145019929749903983484875660,1617136797513395282441248437478981676151693,14674674404379469239460428492884139133164958606,4415972265571236923769334239126186433024471951,249065283611406573668709265,11196324490950294882225766679309226676273099723,315254232085266466592862830977551068431321650674587132481890530256615884602283777229547311072113145146556705650357199,1419778842311542801685991447157694872947063020271639271446616433485489644108038666871441981826244288352048499631113726513063145878525,189059475662666385962948336778373616597839342614760371167729377362161155610077239852580305786019707553992834825151108536173462933040577754111]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 7731685436346655785461184061236038918207883619518100830180140128616338096181972193042523851358453931174972107438619420915472539410358997773288561130697904244883021582117083447867463304665808810322962452524642623197060241747350316958555161700924222051329433031538517213534996964572478879674029293627681704167390311302559584439829911785443448444807424117409884926667517838383324623193875470689253655984633678060336167011976512117592699110406882037614455578865177728630611871361724076520694835902101705423558830210253276007733603100645098503271588481679312006450647718324019676263737489014317850669848924232401660192186625308426561554942031824529454355035340533785151629623938213583034046712553011565621663425398950611320594319536954109954798795995065765710665972958634158558589231633906676906985047936056837398148608647197832235060557713589735272430135567107613514902923646505264239305340658701976530076229250794960459643464814791239055869679314743362867913776709546280008444456093654300142116869672051690383886471635350825923873935173763427373206044847297381699773686997921087095792918243606785026518847720657410731356541545640614469557196542263952583107267540704698966649663030782269658730487616618514538258316767073562282190022126199775249857696352546292590839898570644058698101637908678098595034895100130817376571734313564540224624975828868992121422267369258592506953477986997960551861889017282651093160386010543686001464682912825716233051590675860377201259394539662694941847720848295152090161968116652573333690421656768921492121607852140301700919222638102583875085549725594616565001958892189081481941174310193254536470811871066454881998104892634372654917602857730504007882239067468734207964177706986751079062937425380466595193431005211117992696271632132718915335058306488664124672598280207514855249235870261943842887510431038622692659247740017890013777612785378866416536722612049977000299001721958925034467346573248436441232949264515054034566363558853717376213745311787026971426270271193081071899492304275317376431035188777671937484070889983763636027342526677180346992029092873955016554008839526148470590221546900920533558846716424955227132434541146648985119386647805499720460906532701490223825080265914968346301060421487292066283024358968097130155706768515335338194395148785355131801094884236643323001498302216596608092723427526924210597493076664744309667817555231409755045748301120891464829294319451260703970861338931894509390078628411918078825969361976043056687293686433544326547683265230364438792979770444233123300488576320256390628953796349881549272979986366774453159249341108890651253525687421379096567441851914695186255717662231156403854457068771763652630091506739935381021119211987906461754573143298869041069219213837340158133718198753474965656604347518479731799011715997133569296106534992758441350038423218967217851483297995571189946000815386690076881781962294266856944228401744431063821195174139678023014386578666230010673452855706617936227106799837760931259766887151211099461597831623476063156090292398623887525907603631255310715062900269128883491120121483449322745622431836145346519901267678377480298845121778222736537234402764237984131555389758755330516153955474090195020702939642495625557757316792440220692)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [38483182627596004222761576045060873179259915747953885037683030517304676943717284267780357728888925882756706186257,25962742186043669632255315518960659,766340221295581544033973327370245069265219648781759513,980554908393378670689491465244,2232718759443510352013543137909162640318944339025777598981783046650027924278154052612637635618,25962742186043669560208717403042851,170160737931876750716958757614394225701,34059311383319294513501415104851506589763530140599368566661538983926706046996313322535,8032388858218151860399957738632233,297767842630275727377753324252964631595,6277856098599783372349736252533811159278056465705008903214,319035490681676629395759837846738842671,36348613582981044413735236354487346,8544983077828179266700883743407654798547109778077915523528013674853105488115380923655540557788211,3179240392720226253803887211574,23079880158034933585139985898653270143434571724657397709643558989554352735234059878237482817708151339483920202392548348660979006083019841,8238820472743922955567835645749673076928578836602278783487978267440766299551137860232765076627281114468299845,3683346385255195425952181857247470015118136278483312993892124000563808887129814086,1050917575134115278266189957350246544847944,4697654129892361845431943840247279576934212241214138097647070168735362872799061458130552634426993427093763145,3772274709789454264033265891648747286479710905145052616788390325325120835186635851,24015393153007870083274670648603725,40891873363220765035519320851723342,4035080688742879937803966569085668685011496918653360489714637281861285792462377018634985454372263966512874654778829943887,14317541249997768330766022927895159866923267158,47375057994317358609495,14318020388172696730525442357800960131483153500,11196291815866810011968004041531986138970043485,2765985240045113087100117946989998895936606,42090580737436436659138716119665732620014660652939910888790023746518180253177207625555281925491071202228653110368,40891873368057206742228918483989601,1742442458415266419026415990804232861693110,329669314647975300667699495114605343929,38483182627596004222761576045121670515894589614921832800931998121393220274991618220774625978620864604596567389396,4697654129345215359223825200820516420397288771352762793082519301927883334349562771090652585280867259423765717,329669314647975300667699451133066491095,25962742118342347886217193354474713,110356576607101798487468601869817339775660774077658,70000501414317121494171398890213511026343353134673919012688646629370201106840772008929753695592232155,2341268976410901087159471533793017685521628,24015403004543045903271312713069790,4697654129345215359223825504614508892184146106868592391196852563838337968497492961791225754426222903963006177,4697654129892361845431943840247258768555434011643245687080209755858779406748870833077978194396013413433193698,24015571418791378817272311907103977,180786690560200124561358153000472163564,36348613544294680118145767288321261,14274088619337862504674074154776337211437397236,30506001937267399984085400833799415,3248480404210452950499029431546,1043082288444163888450853108962207389368725601240367371822857609012724152308049062265194067196,7405826668990339655455143555888901741899178205972399240446,4437086614293820216304707613953,2341300876746955265890076960502016124564741,315254232103636856795960768337904630167985773095596979119697433658831770083143294454324929186350212673647625008952583,304677791756888929427993864,38483182627596004523142909572692853701930771741242432296316465550538095046130515393332943540274459753276036461833,30506001937267399713873821238080780,167499604147192101635512206946302473485,3451287888958253027536038881580156238315521366250533600268212341585176,315254232085266469053586715213531614268419911122868586251492585090926732452052604544747960989482206300282043769140505,3307929331389984325761059304732,23139541470327943466211364513458220039019950405749110210624952960301949194267281029386438318074136314416292744218973321671970,14274088619337862504664399796668290998189962576,95279745233217432120282541014364268803051253318412724162321087611516104750344208245199598662550248355123272873664698027177065875470976923061,4697654129618955504834067349700695990165731317936232163136760979372961271730453714485204461887750391061394887,112543654968936352920353586962009383450412436829641,13070103765463135331502226614322835946057890073998031697355,184604318833347729740551726141790969075410631979498589323813859256116978109053012771655610009572937883907060899469934233927027053110732371408,24015403000916268444427422236161489,10544766659305177203909880124860000036937766334167423399385,38483182629838483495621051084190221473243283135049595895189777396121091156091531543283458032786730918956486473184,2582562669392993130872510614224119206366780286061263405835773478882667619920432542613272825542695994876807617723534259698,70000501414317121494171398890213511026343353134673919012688646629370201106840772008929753695592232435,2582562669392993130872510614224114233012865987229282188413498812161049942135702896206437563732844352045585133320110454271]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 7582547819503742078787644053640319347645463739771511440729650856022162782092822627997341890999389282954540344152307848847875014355461000807277204888501907184302122263052694841493741619429502811643709814418943572927058891850472874446191097449534984317227941004197222452584105670229584763035317754577847292650302336032569598926803232721400428180971733559790900821341477969602336357113231358070340470916523354207910295989239001171754407471295033151313556613411376330627194627250292588743133194958907206950210421258283266874149422277132553212237823801892221936063076973432958884723996428239983116866776870031846842445804382435806181494282562274653613814327216251664369560652706286846321216567045491908346118178298096526480231024679303810112067603314598652311938914047751473191720467955428826700179928976825031362220514074176939769237058978900323623964029681954322133085167632367426933803063654818082877266486831597247184529528435009855753505322349013427729451464003308209759524393813489545624847758377794527541981253622140125629424923393491860063609326438277334653836214260387004867326463729769669002005242404169465031577713481232670615735271439018125487105336216596518336415331455539368502363982349836178750475449657978761265173033075201997287787653171943549881214552620108127584954373124317948700042829822920099840489331947897348292033274126822523790373659046173450463483791791632307737602075475055235762189607577598108097899685665440834273927488671250501352730177247289865507224727132435731363343566874226349464900102729562177096642812917636299030630455954281550269506579076344367003207131786590604812413728949282785209040438230999319012419404511180867870982035001004543134093517184556812269179401358946692121380739163057524951548359662144185778149640452376673306743008706840796097982049996795552445013074423883603677477689834952284002383767202673804455647700380017756512981655850206192149500569855371236736951275034683583837057892944472189765984797501153234340494712244813223389144475979563609853281839873865985348815489168030701239987663487765243244478489552567149122600313414663407854282428487776960674791758748055354576111398823245500549831272498991624861065050954890624908244735115350310809849931575181789970470933871919796206760416637030239343061812277076772342558776382961376528694866795154876734476596541102380433344820155512809127568120318174553383083380013851811762187020372994250152943816441848171031000209530711164193444740622666854644707257676672089498933370819412293442999630997357250871829279395730609490176585092891105533109999924945403885025311448219186845663961894992477142185048358826561328824935070937582414987307949561730312947334185450167180632095714537299085664520040174445530944246117148926833943581884605355032597895086757146329834825996843608583874344175406721234541443676333829808922310374613470065613327336320001885930411068635787133283399734271092144610721675314896315537482568220175381078820610375794659885193627739693439026108993477187320336233113660329107621190160847298330486722225695064650857844127340476383885922164795047018415947290296048289554910276)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4035080688742879937803966569085677139688737432690684678686147742639799626054000135334561835326509392347240728308062729912,1687921514361104449525185423574098441320157,70000501418396167529136946047852873655643035738710048245441332152082939024723373598008757930262902498,25151990551133740730670292272985827,362783177365859951326360238234889075796441413332848613704785313324230616856293,36348613544294680118145767019427558,26611551472499923282298785941796584,2177973983284185192088931761632634967275241,30506001937267399659755852475971306,329669314529127008725411999445253895916,3248500954916242623680628405998,1863456085795890490448705384919851415456121035896963282295022224963388896737423898988086920630808168649857527806565459842725694256945,8807608129509460690444832490111629001606666674511506899961118881151502430905416220992865206493812464478697320,1110994602348331540556566695201099694732041385751436929269596780290398296859747233039963836460721934284697,5449926155699995997446590699337467200414966219012715198745066316735036270813205132663518881923024973530773433,5449926155699995997446590699337467200414966219012715198745066316735036270814097588430491011768046596374247403,24214462142208559247123048683407811217653408899835154970280355563154788150955129153607361968508171098325414175865704231076524958163253247]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 145513981306257192079247556129099275679921931265777619953166351468859930499276205106921430732893497845483665345905315269932235918337428332000516303848019458997002027110014770368533282375902370375871031185683701417133700037625260024268565808739754716249142919349503440198897595828070881401617724115096719374906927311524725192518011499218713734798679016772501694582975028447355058353123305142385386586548114448837788481921186957361896795049628885149619588588287856677388842290083150016349110362733721601811463924768499899152146628779751773017173770013892248620041611012230445267545410108275335057246787997704386560353981611434429046838307995843380693359883519733748530986074593612614943854691748341321505324925342327701780992302562150971427624431466997988607159734727467834723446659893236426625418680173128045664679877111730782692005734651814035893209527665746128412275545443742201900203047667324979656744077013724849611892239002000260300162980885175636732536665137323157551086146163314968650858433370635560525245061743319203569497968034959840092900799675022120566148273237223629713895636821796515670694370482777782609399207783017233914652439621801126653107215692200633014827936218391124152815412040506910828736935656071548260092387446035228164490025695593875766289729649395637850960179830228083130932715571180360292167442387029892946567328692880469698166181949927639000958897815106219397544658151547689608856264789997171836148023701104698536343284070380503340195203850980240001744889373311545268387304691859736816532090872405889428369650544184227837462161389753135756977590268283447123187745769490377515400631432696229793743403928680170542576662223287715140279596099396414499813362957902936938540584727968208027712264723712685295674189243482737832143135633517769190737631321544347743357791204743127591057526704468388016204299639308374931766650391993117177682191266923657215134642339977990004955541232756378122617117130824245731965395735936515623894481216880408604615840167314716340207391341223976550512444338717271660651502092078359698330271118264237089532104775261611517476190418837121327170158064268849907041008321328113412779473720947203531452253908305769059736766688691242214204994698200356305215374189835331616573405453168259777383661575782688488829833124970230880861457168305933360118387106580257361509698086603231738316680377700092337708058619322590519075612960914160540077197430706119532259343179931334288480364329927218749654548771622271507392317752546118155864653146081888803759068581062977682927776296865262797197386501208119953182151070290781818961658533165952037647915646591516647859434673227821233422560007074466995644824266488566120575539144072470976535158246586391705443326646104145323270785934326620748157269741681540093754588115060453720525069423086801951566063126652524717631211373976716609271691494161723428780866830914054181)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [36030132861737791200849036777629656211895975124958627988671169721506243740110917612265127507708282682864206158071716911364149,315254232085266466592862830961138308811828857332462849395157068134321580744291548371363065648159210002200529624741942,315254232085266466592862830961138308811828857332462849395156945525691537771338124347424789803160402434766523307505719,38483182627596004222761576045060828712381452311091656420307259293740427336949651900771440077539798222457958152248,315254232085266466592862830961138308811828857332462849395157068134321580744291543054207653975543863750872237191837753,315254232085266466592862830961138308811828857332462849395156945525691537771338128999885073944903205552495496595093562,38483182627596004222761576045060828712381452311091656420307244326866642794352134173924114153389964639556230821947,38483182627596004222761576045060828712381452311091656420307244326866642794358780313883226855979917274173518493756,38483182627596004222761576045060828712381452311091656420307244326866642794352798382254002661518603812837710215230,394058545146572388127013162577481198879509774156965558335903241286784084357766464894618824864411124345224501986965567,24957445384501127113329131610548344481572016489086048590485348636896057151230115623826808389565341372269875806776452947490880,22478485501537694867259449205425448999191545819127466070873367610987827687855015853881165511087093907579090613724190284560449,4697654129345215359223825200813089442429376502818805715369536660994463231732438253652845965989985917914429506,38483182627596004222761576045060828712381452311091656420307259293740427336949652631017418807660198138438276462659,4697654129345215359223825200813089442429376502818805715396479809187981123299153500789119699477340088038438980,38483182627596004222761576045060828712381452311091656420307259293740427336949651251734332760686344656145111693381,38483182627596004222761576045060828712381452311091656420307259293740427336949651819641801661309767019385225066568,315254232085266466592862830961138308811828857332462849395156945525691537771332679164940056892867872148312722419857481,38483182627596004222761576045060828712381452311091656420307244326866642794352134173904302274991922628599799199819,315254232085266466592862830961138308811828857332462849395156945525691537771338124347424789803159074233164418395519052,38483182627596004222761576045060828712381452311091656420307259293740427336949651657382524832096403627809899133006,38483182627596004222761576045060828712381452311091656420307259293740427336949651900771440077539798222460374071375,38483182627596004222761576045060828712381452311091656420307259293740427336949651819641801662637968621492016101456,2824651058389641536402754457209255375856927539764295680007928828284467658162199582404163402377521117006386128241284986961,26444821314279186460970941053622075238161973820570516307048196937678388011841911069420836590147452389989120538669364929476690,38483182627596004222761576045060828712381452311091656420307259293740427336949652630938185808704785594775498766419,3228127601840721003536491827834725981220944069893861853887719352743943849101795784841410716461790373098290436211201914964,394058545146572388127013162577481198879509774156965558335903462005054085656334172780594702490280953000427916244400213,315254232085266466592862830961138308811828857332462849395156945525691537771338123682810791908283286142031630442805334,38483182627596004222761576045060828712381452311091656420527962596867941362066666452020129554726878071168721598551,38483182627596004222761576045060828712381452311091656420307259293740427336949652631017418807660198138440692381784,24957445384501127113329131610548344481572016489086048590485348635087933050451844842090047393836897469121480816536490088708185,24957445384501127113329131610548344481572016489086048590485348635088202778653810940373873819008650105387309227340022686005338,38483182627596004222761576045060828712381452311091656420527962596867941362066666452020129554726878055775290374235,14538282991538586475942196570189532491591852895304686799349018838801013549301918163222503251387661668762398780185058917278009478153877596,2582562669242502894328732311233645025786598341904615195308571658030785820429917402431896637434158833311586247691611519069,22478485501537694867259449205425448999191545819127466070873367610987827687855015809279675114756014370238376297897822917867614,184143753228596796352589407890845278201377143350292202052594627469212284418908289509619098534099743739966702128557811898360379487,315254232085266466592862830961138308811828857332462849395157068134321580744291548371363065648157881800598424712755296,394058545146572388127013162577481198879509774156965558335903241301750958142309055766773600734656532992043557863929953,38483182627596004222761576045060828712381452311091656420307259293740427336949651657402336710494319551170903914594,216635976206575095488273949111272040351022889538121082995037685283987152593579239781573116378134051080755182058240151203258415203,315254232085266466592862830961138308811828857332462849395157043614392926890069814637810631243212272102374574687107172,315254232085266466592862830961138308811828857332462849396965069599529583362831654917741456356176754049954824908290149,315254232085266466592862830961138308811828857332462849395157068134321580744291548371281936009744603320504740619597926,3228127601840721003536491827834725981220944069893861853887719352743943849101795784841409337218312363195192907336354216039,315254232085266466592862830961138308811828857332462849395157068134321580744291546377521071970784072444887835097544809,315254232085266466592862830961138308811828857332462849395157068134321580744291546377439942332369465763192046092400746,38483182627596004222761576045060828712381452311091656420307259293740427336949651819661613539707682942748914202731,30506011840789484884316310222452845,4697654129345215359223825200813089442429376502818805715369536660994463231733249550034573590817860995382360175,573444107586085859280252099726725351104266995617192542042685914236221945962118875084062822492193469610096,38483182627596004222761576045060828712381452311091656420307259293740427336949651657412240230808602593370096908401,2824651058389641536402754457209255375856927539764295680007930636285926878757093340981384813195041006986985552443663825011,315254232085266466592862830961138308811828857332462849395157068146295299175580456048400535588211867713147637514483852,76360514105272211387557434481145676577540190627865027669026323753186434529627413377677661359707559670050768140452,573444107586085859280252196083838208625561667894576415844414865974660168016202033841450733984517791529125,70000501414317122101270264480678294591410072855266243566300631292118813329769128186148923533489715366,38483182627596004222761576045060828712381452311091656420307259293740427336949652631017418807660198153834123606308,319035490681676628510171963126449191214,289791906470754029510015992413751490863,573444107586085859280252099708629082327826141242036505143125170815427347289926360642273932039004585310618,980516218044207988565208054171,573444107586085859280252099708629082327827786746593826349167325784609904640431372392949784401697711438236,3327633087118160073607155313445665660600738159061420259102158852141812855598266781,492563560637558586157710762827841447715910331138999579755634694107999219630114058786623875160213016689250909781342622,573444107586085859280252099729437461106057356634668115547711280154349647117829798391012944267465849944479,625545331550389954319838836947805878821866100589891859943159014387419626564241972900482529199265843802896983270734240,70000501414317122101270264480678294591410072855266243566300631292118813329769128186148923533489715617,5159972247440951675315934116258,76360514105272211120502016988319539942025749479047631452079992598638866960623688542056032974835525961724060613028,552897882625787632451679925124966988556650841147632312464071636144085276508271009228508632857662148815219471679601085,552897882625787632451679925124966988556650841147632312464071636144081987549751298006166293131118382685568760119671239,67492417312718217119046758234406827745189257624393570526282594384637603595292311324229219453186742697235157465552,303964113927819619018176810485980344534247807641383777552365950527170525867845858922209216395117964680187505513819279041960720872,8807608129509460690444832490119039695317854911018615443001674907254111709924017217091390491870318904775653865,4529418258783513590964329165315628808256490480180961493869314061705587843593129568022488699279245396078663038870879320567,70000501414317122101270264480678294591410072855266243566300631292118813329769128186148923533489715704,496694286056363951316607071306234329813893568184218967122045526464668292889087]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 100397291254503783802579121907648722934476778937752013237707402851983598974821232055751738254302468148019408473094828892165799798984547031766635703255977055499783407041106113173736297937182316161210458465684142013969960065932467133673368361022911013236867727613541094621756301558670833216103098728393509168103465179596541014527758544106760322970518624713784506160878862102939194951197304507828211803635267682672281580092806383368206578061172928440451679802515168415049400304621797455537800331097430690897683101538509914212817116482456935107244839144141525078354872098993171623950650898146204120028247103165485046383276023338739707073680891392584087437534132398781344483526376619106102999180818131828276840927124863504723207505622810469411442420192350374441457084033214079758620138122692359739991049029140624859020811855599652271326790335660842405566382488180775213460268038121781425368297798959443713455742082626548050549312270733385510990216063243077141828253441523174167310066001628987381546106455680225418955986981396756226878483266623203333849278103082018621416789115627064931868073455542120082348688761672417103498503801260644852403066654711728710357980896631623639678092123743875108908888892441155818954201059549893237124999884836786969945912187040928305269937320800874862534663586197796672648479489377307098839406781235419017430447845078687026362775570871280039588391074936869334210153213536056572622444422602719710517727909905519201765204145747721495410887952999195372654414099222568239927801956941770735469408001572027113626352899516780200537790511353411332304467862994676143889871028847339437644174353612733265010575458459113237798145645879097335789729549607659997082548947199910889109986739153873351167103901477440077549634206431566932270746387118656954166859614439945027903896578459415064223956167158769605114702717496696176805941479305621107746610063519241970724814887253312647862638908900901844015836054710705309688507900071652423209880532245577298367349826045931487384678694974680570029731543984998669032511315783255966463245957307733278103502179312276561308172245634696968398603748239362721451199398348832863625660235411449066161783382640960113412667293798456012565508882459187160715923180205742857949494786597526626158989644155238788474259100468647954296994178830454929567185933695570162033771864663874783418151182049549751212557032684494429162917133787385563927640604583875192138878432963099540635012439059226722422364480255096558957289329324302055328770950900881475960383719728470093586346978761853094351145689757230943146679103276093296748986057685011619460354260403589452296093298462921799642537534977348662561754376150410090577295232869688633138651975921005352445275579520478181757008702916792562268304090999614145907764098287423659023584357024368326993009553736296195382723097468548463581820116818759213821309123429689642715005758705878615995858300248085364665584494004805585158568261169866879487904301172801684138371342439998381495243866043003066184776990545530699922250006655253705686295367011180272524261728016865801188728887878726094727165797399140300253942868093977652249584611781734997607665107473)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [344806037401079289111664362452301681623160100068883750000967874531476932544824704075237752584625594723390991286516235,573444107586085859280252099726723584014557759107897192716065295085019678022810148932439654033676803619395,4536101270715826118770638830148,506643178420609789378596670627011254870746479997748722627869940781504414628476,38483182627596004222761576045060828712381452311091656420307259293740427336949651900771440075916322603389815995067,4697654129345482430944568788242503292454529088448996816821971119517907876508272985154943667632856651142380293,122767991911529346638401581466567589646929342237730995494275853879317861372192273589846548368242883420,70000501414317121494171410654212794789932902900242191666846155115600990145113073338938821278982847325,44285055830793451089643583768907336105906997608379794848447578749107747679,573444107586085859280252099726723584014557759107897192716065295085019678022810148932439654033676803619680,4697654129345215359223825200813094870515126412684039194378453919973826467809453716609673764966578168514329442,492563560637558586157710762827840233429265307085350849008941986094177687282317000939192133110443057617011818197269347,60127387773139475849329927103007840994783362681307368278883569944317729943747775371844796726405913034479747840868,315254232085266466592862830961138308811840617908278222083565876224461159720448901664049882499286966956980743125973861,329669314647975300667699451126624041830,1747805223165612392653747998189517231209319,4035080688742879937803966569085668685011496918653360422314770613984686305794839301085908770279402910161443452019804322664,4035080688742879937803966569085668685011459862469823110217150250823549003585239090307408322262412302210947790757047679849,4035080688742879937803966569085668685011496918653360449281299299364610924630474264835768845936478276164550252576809007978,22478485501537694867259449205425448999191545819127466070873367610987705079226434338039793944109064387755335274853954972924779,22478485501537694867259449205425448999191545819127466070873367610987705079224972702461876909072145105607894883097883541879660,334955535851980669308594602427265778171890166686884553296467179223711864340693786183453508522592717113124982832085869,22478485501537694867259449205425448999191545819127466070873367610987705079226068962630461218379513472593113539803087988964206,4035080688742879937803966569138647534921980219542879369845911640065999337761196915159975718360576589290520384998576601967,2743955749699425642976006983084161254784124245498958260604659132200647592678963496414851141817079538590719859361665104752,4035080688742879937803966569085668685011459862469823110217150250823549003585239090307408322262412302210947790757047679857,2743955749699425642976006983084161254784124245498958260604659132200662559552614234531210341156740035429489294176979893106,492563560637558586157710762827840415650817494952802779344073358563747042678011627548882617719509229355954269946231667,1366734840804053956537292051786639048031092,2743955749699425642976006983084161254784124245498958260604659132200647592678829675592826219629077171224755822273253981045,3723877189607818858133502344054,36348613544294680100126970463435639,329669314529125799799592387015102446456,38483182627596004222761576045060828712381452311091656420527962596867941362066666452039941431796592361636341332857,2743955749699425642976006983084161254784124245498958260604659132200662559552614239975728211802623768015025709683128253306,46359132374085425504397389708109388378451410777702728409026564983339671117417808459867995112768224603565642679472818363677563,26444821314279186460970941053622075238161973820571421264042686191892962963083403293649062057877662066920773426593560650693500,38483182627596004222761576046275241351867662919985283283629071301648991379452951974391366259213452228507987983231,56211273518047545314330841898922036087742513912290222815768420607832931200,343917014569564664142429602835317205363937290765575134404364839954934225190373947236529570993248455744110312434030867770362674050,337644682622688423273093164504631360387,4035080688742879937803966569085668685011496918653360422313125109427365099752684331903351419774420174295809872156455713669,4035080688742879937803966569085684102031825622039267185242924326572128624559328875643330726883415017159072298483876739974,4991683760158784831758849031047,76360514105272211387557434481145728452394843810221993640580420172243595605693672971727694322486604010481877367688,38483182627596004222761576045060828712381452311091656420307259293740427336949651819721034661593381180550640941961,573444107586085859280252099726723584095442537229959119977183080795588334436399132929861265999370515495818,38483182627596004222761576045060828712381452311091656420307259293740427336949651900870480116828628960735347719051,9321351819491236741645194638811723571733951667689291191089045478086361149829501132447238846790555886866774924,2582562669242502894328732311233645025786501999267535662245125697746465077423203328067677429284037659674641152223217826701,204715715824816203021845010916611603344,2814864261346811340001456716493312160283537,343611360027686931152521571837562436498,76360514105272211387557434481145676577539638488157284423923328972717452367591217288959887728783146668112864197523,16588317414080611819847112508097432970388924928769713940691893578277244680868612992734771283278745,2024973416778504029816949071406489335141153346980365192319196322766927844766138309925801573280,72151925796941502243179485251699184624480758766150692143827720544989189242849651313478179484390681019292458269601,213345555899299786530582056693257059235,24957445384501127113329131610548344481572016489086048590485348635087933050451844842090047393836897455822706504952016053320618,48253156474634975049120713205640952984371911714018674686258315852697301758318653561034534662020497386957478935514,395289857840209715602396882583099428068693682478697107644804250274478951519064288544557386842087890769077425169087486,352697159926861687247664369431142588488256086960504261962250252441406235077131664393423217846848472125307982942941046503148469247]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 9369084769185593424728452260306360221626235833613783488457948508588704779148526862133362490604978968883524575667226111236488502802760199123723253309386799668405109991494981713224458259565143139415317716102259267042777114089101967300784702089039020426082172186108210502283547080480983833783294160492610571702928322162344135026426659670224836668476462207129567057824202084059227404126904130383108824640884035473767449835331045521372947976528071267833705534123104148312047647642017454082447997762604928381734776160929899257086105079597342724675480272918239362155801539178548846107510611289806978828064610464712514949212621101194698810758312197688381305764804912548462865859564425941673373519398032924799519202412572513518763123467782976397746857329750472840347239708035356283374110783360961655803504536639862176539574375258735490451966896987870657980310533775982333360251750977109665294320287963608978519555022140531984793594324189912419325646539426269142887583147784062797944097365393083671392009797805825742334502329543507615322298806944407442845480646733579546333264156947688739914950506999502651647704639307598519684607407324315529438014066865158772416962072961486216612591694186109523295085234661314014199438453658500840809675898082743568930525903355678471300835477185308182513036023551325435129307649145120654061185959858310733266992531817760073007115655470631109896448821926360134496145540435507856157465396678064350451163849192446627292109027833672090177785466761156030190381519010369369785510206186351812245588909211583959590881356940682798816248224478679652589261419338669025136476835639067725469005821575440170184340486906840849528969246441622439438132676546348901697186306324458664565492830365951833021052515980124991761900975338192664429341278452513539489573957888520154498035946819337206916797892042161611172619545692354218432671572438865742920375404993613497700468254325622798854289520789296643216605552819912768029973903591101028056837251236140916000059767274277149898791755960944058870175473706678335389552007868773375465775664826746464371406178871418633333636345148234615371606795766482229645562795840678404068860853735648785710987309733227007059390413942223475654082743858995201391219745338669177887979156233561141436975359776706000057512996860030397271338966193511411243491851390905601765707735115701974503554103950505233355448110825790565004020968304074886384938106137169185215369725041903160122027021833919609734743346133049587331556933222111264295593730616242605377674274976752473865413375936786410240377193321024895856344331646948785614052681260664920275566602924222934340785860461165867013866934609862019113745359544490077933478630480997376805349833645659734817095697851839275298109760860422122242953771616115376787502276320339937748703795542971486940150551107593012935559978086356204980508362150776825015131869667650536240800598310312654297043137129970510180782912125142191410924341840017090041357438495957702190450322758474102326301232364199777588029297473221165456794983327459521669916663378913431704905247568072886442182985540483829520139004341244747531098530671135575254240121)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [388075961733464935182220313,573444107586085859280252099726723584095442537229959119977183080795588334436399132929861265999370515496027,719028062740489468710433143461360826788074547965457174621909591540200862185326442359980767104512829799568,9101175952356189843933504302383257764459474521663237772754600461091427116914706002683723273799718413776567441,38483182627596004222761576045060828712381452311091656420527962596867941362066666452020129553398550330888163540117,9101175952356189843933504302383257764459285797098647975523693049029811214997140510447350965272051154728107160,25487600020336840866401771865196362704848655051142312557999119863996454098205199982531768094196072793440055751914259728736610956330777762,42269215117471162128214846781701283,315254232121984845723881340430792229454783570362574500157932131433335208920828594716254292657952989298380282571898020,315254232085266466592862830971086898600958386243097860253957581626730418218075680749479645126544051558391121270914213,315254232085266466592862830971086898600951148906061463692460067484633758236472002058406170488366517090462290491325606,38483182632078228237778483939305692072116803594952680129365816001460663772668424324363556786796853399828981464231,315254232085284388378555840636597980237977444084387814000359874465587581035546518424739978991510087054750226254511272,315254232085266466592862830971086473590256118549509544510408148555980747491711006272678923964724889069604819773275305,315254232121984845723881340430792229499245017316981774665228262593449594566298350123229877000473747344986407537065130,315254232085284388378555840636597980223156961287708507518919535032795909204608064059293187111366074564112407481924779,315254232121984845723881340430792229454783570362574500157932131433335208920828594716254292657952989298380282571898028,315254232085284388378555840636597980275038149866937451548751083211508277733764184969600690567587863522610870938090669,315254232121984845723881340430792229454789902963485788638003878328155394731719762496354823424497780621333663949372590,315254232121984845723881340430792229447370161338664119115468461309557411848033396993022904310796749709441325458373807,38483182632078228237778483939305692071212177897786147352619167681080289492564752569163239880238591024767160138928,38483182627596004222761576046275256176873588017719624020082393863812199994112096663059744465141303239343064857777,315254232085266466592862830971086473590255213923812377977631401907660367117430902600923723647818330807229757951950002,315254232085284388378555840636597980223156961287708507518919535032795909204608064059293187111366074564112407481924787,38483182627596004222761576046275241350963037155413945919263071149858123375035700685065962881779238351153364319412,38483182627596004222761576046275233933032320389845176596746844030789026524927308042467329104027762844218496761013,315254232085266466592862830971086777087803651129397370549675683805295888985505608114025007165905059419327836908010678,315254232085284388378555840636597980289859537068282801812333648936042806748052300928988554216439550789295802903805111,315254232085266466592862830961138308811828857332462849395156945525691537771338128999885073944901877224770611884178616,48253156474634975049120713205641101217245262862668360063381478986804456044250409936383597495204479832246156639421,48253156474634975049120713205640952979848451850001551520436038097890529736293330276320875267450506942740590345408,48253156474634975049120713205641012281681735283075657652309068462562029754181995688638159998314864480197185486298,48253156474634975049141084561083072907081818022790518092539610483518409830939987919768388852705700434736159243772,48253156474634975049120713205641012281681735283098695519654150259783962350991212861810101708604031025326156004863]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 72615718116089240150005781183279167551716542635673243646308802906534699501891714758250410539872782847865588937349593823994989215901132260619696748836414538493203271350553569782699544928065452144299633047145241950598088111340437699801552403783280133775936550403003754671848342996786862144345825988465125230149848791698378835228696862465207197445882420909370186809790425217196747110983368256410742169296408880424772379132915131416467429299820836874183654292714893952272438678834532120929456213692644974480804008890805763886307261357346378582899410253821323888867640001952806711918298814098896189776841203585553474765449682411726365588412634637120156358182607212594658620722229486468328292495962399216309630463814206979508416926657408611119410546015989231726594492069459375723767836026768235815465987682280881111983272189021425618693838771791113313900473873813470946586603014047777214681407830942648996354307733252612784024815400782452913476324863611555353006097414138782015395692787471041525423924963982320722162842073636809641360851934575761688180323376752167376665565482329741875328762399238115051267723186381915638873718601076180009216993340593002977957825547761068408483126142513232111649719672827873309483855343591362311858314741261790757161528790685846509259063559659589199384651704135982304073602337713207173344758264854822055210707402155512197968735443630583324236245181659920928610788729227501504504494761470585994167657299442134323991177078358419117297716983914109195393822127575971983541155955232082814590380493670163222970480086464427749826574851268618174649368102744720952164588141550524475006053039696612451394620110246114282093475758099919758329745870124597765530588267061244769434188475369833590067985946093653830228199684227105113152863400215421774955275169844822126051022674765962114462459739174150160737600169509224617868111541840811578940297104102862335040108715732163521177057148361275588537163669983911149665174570285336882402362816271675962070079368314654263479016484419869470765901948993608078243190390060677522001248575330219831262768490066090270265562508941724056554230884102072597272383125529449784315731894575475510798614592466362395843398592133387037028580052016082285549371248820166260933147065577587439741512492129354905113778707679499957062011342708157053151711502858867747220282140995193378077994148920372394581244292034345958584191259368485481320414682654946554924896755260930962832790112401423284506009754137602099255099397582965805258719869745776467897639174448028955186686151659203854047555899572607567687492958988813439146781251830503716343693406546011807023537690717547755973308594259371346612373236781756385644529234444531345078967702169701660613299324721967412223640550098452603945627588449911357291537724360475298878776536315196664775766921169794338597916431171216060457342948922706256749510635237650740678019000606083446532795360702498598698624900183374696831315610294077753376)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [87771980315001155848441545832685647801278631343439596511463524176758613385002258818270337535874023146,2417990701541365506043082241592586822071724163481247625518440324870399873035100389063873212079079950380048324504782698145055143739165,2824651058389641536402754457209255375856927539764295680007930636285926878757093340981385462271773286167907654155173478175,344806037401079289111664362452301681623160100068883750000967874531476932678629175265610115816694291833953850256113441,397742645635668722782945061,9101175952356189843933504302383257766668087272529552486013311671050249300960408148067092052596688372612841254,591068576128544784188408363080688009221987280617834758623825117870257597154747403108866918907582668965231272111751075,22478485501537694867259449205425448999191545819127466070873367610987705079224972702456432391201410090192480853341381870075829,736946020677911902394892681705910589814523145660084526667411448244746805524660623425616984226020334878659,315254232085266466592862830961138308811828857332462849395157068134321580744291548371281936009743274992779856445554628,201346684307974976145479956403599243332343052754376826174223140796111589996520348392938221523511382204315347077050241082075722484351206801350,6037061801393454304418960848534801457258886856239795166421885770882592609383801314983670524624997902058635215,397747368290381968579870675,40242836246231176733278310504087508,329669314608361218967845431165408788437,49455610277015177661800127271197093537864801301562637960662851177981513213644188547977923642239845336682590224348,6037061801393454304421944909496079398197230353815158975384227135434736656313927627642906974523565045960523752,405140359389308335405466642605646590262188450826783965211263919524998194904567763264324808032256189834334258992365547,3318909824117213883641582736225460349783276160635196890493078519589938110801255928953044948219913262687553769093235589110,49455610277015177661800127271197093537864801126318048110511728894519450240466923032260680704842727912376167940089,625556303978039373219738047925169705683355290839143522656551428767214198111969405427882858607480074106584391636598783]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1418729687060356709337665339272034193202842359155308561285611027653142164136091488443593667052180376270360752607332815198056409150021876967121248896582108675523171954211807836025247615621908446129597674573441978172296031674162042995759701671885502610067731386137590788721742420108302795918631054111814118685324964518510350684034669834613004965109379862609091818028422647772683545149466213101107460891680264969867026765850020098077175513595805248485470380293736948985583123006971312375529688277810850016850388902275838723036770775966691137424206164289846995276547579218344987452920496103671877157195614777955726908043182628169258350555898720309049962919297362431424399534671474171404035576327289375101887611679968992440261854962995239666440080163241874921048790151067721238818741051221436553967013708083392768506034704256292407837055530475098422848851330352238381702623912121577959542333198391076615602615169377910446762825422966894202500813803856254996587546266995733583117755587650064276711460239717515432599585648468635648550378456406824435722466470468198771724738384147664678048787786854767874519057842797888775092820019217930678698877123516191651649781314124329671453537669114800834653286875216089931175898085406827704024784358123162775671699000325244955085151111314324561657761860513053374508949422437461449312579124566476549793907546027133978414558554526285522158297314475302165780391696787319536930571183491119250405146864135347876687787970610405489571982063633395217288941926175264216949519809884647136217700345320454464841851475522273237498346100866679661122684625385184185503141275828247962888543981743369409961641780845087183799770844710042359847819009833271485259530926558788093623362124469021182040964083061637646571838460524755081550022732476851251029969014642048344237623756397786158499832404849018380841304556280966091260157697801785645801273568631034544523002545606852515815218246911232883517987596422908607847445836644610869421778683971919935652006454969677678990928627893945956438514973965526339254414066268880350062199879657784611110179043892457558817094115210236041021359129658867863166331983572286049118436325820349039815002135976228687610247792587667897018950706325061335478753740057751805593054589324915414529708014108960170245081490023684329888257134819714531337126564828059725938805235444080194015594347341537691691315810122973880479390652241128449763536581235239675985141244920443770749333523988017521516680794027725294697732550338492134488079918791858337384043180789861254171223008093894286719683982330438780786874207348424352498276009367076049378704891186204084871988771339837954876967584220100712533494571080280692769430099508022892103123288773922058051575672343553270147749646293528042707180103786730575969293199676852460662479156927960224615006054351593994385126145713894610221506103165093291961312344378454706302022338)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2582562669242502894328732311233645025786501999267535662245125697746465077423203371630467021990246737558185273810606997667,315254232085266466592862830961138308811828857332462849395156945525691537771387132984521875007060457978185272065638743,89959231039784167772814048059803269166631800774332808947889294783168566384201634741493850712897077592,573444107586085859280252099723105964892068475318041157112414045656549345199369169648350712188845538001244,4697654129345348915451573273870993811817826862141081674659566314899394524292561974489948713334015990398304605,4697654129345215359223825200813089442429376502818805715369536660994479567281352924514794895372707236338057633,573444107586085859280252099708629082327804748879248744555234351707517226965228715751758312919913436660130,4697654129345215359223825200813093965889429269189129792811927472573623456815373718973587505116009203778044371,4697654129345215359223825200813089442429565229028096625452378732827524338814413782860183112192947570163696092,76360514105272211387557434481145639492405538740956059141085202852234600503627028679056816191011919099139132080608,573444107586085859280252099708629082327804748879248744551945393187811321534872128871483798497442998108653,573444107586085864750929243035503231448213564977161907395590922342385036237932701591050058152455922893304,38483182627596004222761576045060828712382887928256618906685287625056293911187610066432167973569560231337464545791]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1189500160814072853808992481704076773082499261242792837486663099966448981258819330963848492017172512843958691650223531467875924050398026175111754189037160492620402352255931274537515931102606500108406528490577954580721946997797353447139583222916562596125325684062882389096106813768765404843214640127822807358226271108757713104077051519192696000974943019558678181963374188754760026958290828254330575029011153615515915103962970254284667237796500165283873346836682257733753061419672265514768281277547222417863542037212591161822905486532170227496454578030824328157715551157968262507569413541114780447977612085325309140166710785295203785209366502659144949214778513910168008119834474441261257423068756304711989940542355492391000430015775591377353806253812661725495642923719095182948745567758822512630228422986211072566855100256145731730419366422998460129806475227899969718864078053385065659731691758849768952804626905328678753736859282922944572356215089791246778847545989685456510975530654249393490511212667891603992501580932518924444226624976842194124989956597527921300113262866579047423373019637565437937060755050371825268638677045954014130242473638977703306941180628452307638681589294450224617562052380331527808673549189976916893213750815727180779224682848936821223586078631492422662212598948616623358557329623154579464686340619761947356369752567455313746772975459243933104897349071926313406580794636206081459827742134643421897702620624636332814738005832578495398217037688459959615275304024014112830062234437316479113429822266687059735232637994262414342192617772750820436801707086047034310587618040311151756082184033510507533842861679934608825045546486899290139997153323779909277254127185179131592981236727564552005360873100435930923001218665337935164505997993140449122282114156482338333417209120339493479491322963883202635457943184719837285632732813460708545212085955583903789446297224074936264132685180127602665010919766267112206238125400774064607528951784216669335613432197570089807869358605509346931512934100755130701645151044918380313114880501027478277388297352636053580133992222803843393993799559265228962126737139381694001538144637253159554135299790025296516529381110307989608985890741972149914069890030844282155935667686159200387594084364081898849974120828439585630410113502762023835556464511818186448368736584434231735029171404619647670247094475762725409716370120465559680714940773341876638157524811721990108090977117200170016792020934348368238699220356713744530820178480735070267865151065767006869597923919693546631501456447941909533114321831340821961652752956084575435159344092857516816070813078189255811124010714812163277042976992497284407072669866143695030316834636974215671461790767767155862703484327327399660066030095515718058338132271899004215279956682076661125316993555930500608165892281797664832381119211520079199555289873006980)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [21156353386434583765391666308070446515577075415792459102845842851514963734284012880586473620342798383850641776014507437572637,33055381002181672450490094133949924165337595964417993423803829497002641947937854989282166702494156939812033238644239408153120,315254232085284388378555840636597980223154245974986362983564407949574138234422145354662794862735120351679890665357857,536917572242301313456217653039010533740512665115543850208226124915458339496406266513706721010804774532957369328255523,38483182627596004222761576046275211701855812589706992635483722514501586701507503528804436905605847202252229558820,4697654129345348915452568041849547473744463397189047009296371205582728008709374933864314065527636166038372901,573444107586085859280252196089265962808560864555056305766697111655282198547403935280800308234888719483430,573444107586085859280252196079311214946095227957917092421893998743731391230078878511863951246814475305511,625545331550389954319838836947805878873740956016069807749673712676531340300344889834600784115311917025440127445484072,4697654129345215359223825200961329553117736800239557430190060198370396920488873591402462938530224636350808618,2582562669242502894328732311233645025786502000172492656734380916608705000906487737073600825435462844863508401286822347307,70000501414317121494171408844961400456867349406945550906097594908257479744479260222414071155340198444,573444107586094014386804290209209777930940088752895195600273605266017207519941526464959086566947992748589,315254232085266466592862830961138308811828857332462849395157068134321581279525777989933270093972626864777347658269230,76360514105272211220683447299824628265285098151024318475491316836255655142467917973539434960092652244588933792303,1674865808095913847295117280490389815238966960771833119156272955544719828277100701479262853369591164660443594444559670291967407931952,9321351819491236709045656370644475089806319531113513429547540814938479482625155415680054784419398011785953841,5366553282131442179345299892149720189650231679580562575450609534309859109343690867672665303792185712851766809947594146355,661253399665872450285280403256580079995206756084809368552927605934325385120731911059855916350858090922748371504579124,651402898116773830482210643231544176543936821267193006885940532583263954677857608407002349787136862012546714507002421,646477647342224520580675763219026224818301853858384826052446995907733239456420457080575566505276247557445886008214070,656328148891323140383745523244062128269571788676001187719434069258794669899294759733429133068997476467647543005790775,2582562669242502894328732311233645025786501999267535662245126300446380240137223545249461555044059285653749722134226256440,625545331550389955686870539937188331554679992538405213288889908695677399330348601906703153698875795817592718910145081,38483182627596004222761576045060828712381452311091656420307244326866642794358780476162315561967937158222083899962,9101175952356189843933504302383257764790812266202519135831058076510898377893706507636746909592481783739433531,620620080775840645785335643628382569153156333988180051242529898217794690613529780338193083589429119312394752717079100,38483182627596004222761576046275256163302766996981499931614882628887232171262910504388779426363893808377194725949,9321351819491236721274834875466862709822490374436052724767054198002025494142620843786509143335391538098324030,2582562669242502894328732311233645025786501999267535662245126300446380240137223545249461555044059285653749722134226256447,38483182627596004222761576045060828712381452311091656420527962596867941362066666452119169594310946791016326349377,625545331550389954319838836947805878866330262304881571242565169635975314197735610815999788016786631648933687148528194,38483182627596004222761576046275211701855812589706992635483722514501586701507503528804436905605847202252229558851,315254232085266466592862830961138308811828857332462849395157068134321581279542113537630857732836498246732029968368197,70000501414318116990576695582178739220839104849886307808903080869071134414199465722505984250891846214,38483182627596004222761576046275211708188413500995472707230617334687397592675283629335203450397170155633607033415,11630828274861489546148969604591909654365316333009823726416975491449628512957614741063786899208125740833311307976055234322356367941288522,5084119701715686570274836924679876315454823719667942613338701202475803382065921526650940656843927640331006690962763268683,315254232085266466592862830961138308811828857332462849396965069593542175638050131576328253729058011531464071043990092,651402898116773830482210643231544176543936821267193006885940532583263954677857608407002349787136862138656301508575821,315254232085266466592862830961138308811828857332462849395157068134321580744291554354024861618083803411471245267550798,315254232085266466592862830961138308811828857332462849396965069593542175638050131575841386766887542893909544276181583,38483182627596004222761576046275204288446788679325950171813598736704513906309780297416089749366258263295116034640,4697654129345215359223825200961328648492039633706780683541739817996116816817118391085556380267849574529483346,9321351819491236721274834875466862710374630082179297827761834666984187530338709561560140067748393476002267731,76360514105272211187308649863560356353006905674469516925022774782250237347092262644344562067772508105398072492628,315254232085266466592862830961138308811828857332462849395156945525691537771387128331574822937140074978059437083837014,9101175952356189843933504302383257764790812266202519135831058076510898377893706507636746909592481783739433559,43053852530134182509637813167945447613850641480048081941574997917943423646281694262543861538678319280295762667406538330718808,4697654129345215359223825200813089442429376502818805715369536660994463231733249550034573590709774604325470810,2582562669242502894328732311233645025786501999267535662245125697746471064830392864478348328740006097530716110668811059803,315254232085266466592862830961138308811828857442931232511521328702731060979535449227400258404833262760405150032052828,315254232085273189654844951618032719871718423753192315041528724044633910064431879857490456335893387324982059396612701,21156353386434583710340975093626020051243024377999652145112074653055806052021595896850990522640445422500625583284815761883742,315254232085266466592862830961138308811828857332462849396965069593542175638050131576084785585651677222039110484607583,41982057442573811504105546996339547836193886523772817218871316035804694723063272512199168298414335046299230139925635136602720,76360514105272211120538684631268571417298467764488335773830556301542621734853980382483995109911266345467703837281,573444107586085859280252099729437461106057357639004393209580202368075954831056424967389815381711372010082,38483182627596004222761576045060828712381452311091656420307259293740427336949652630938185807376583977277960864355,2582562669242502894328732311233645025786502000172492656734380916731313630949460641493640289050673017124945592626318525028,76360514105272211387557434481145676577539638488157284423923328972717452367591217288959887728783146668112864199269,315254232085266466592862830961138308811828857332462849395156945525691537771387129661208466914128981290330048958677606,315254232085266466592862830961138308811828857332462849395157068134321580744291554352645618140073900313942370419851879,315254232085266466592862830961138308811828857332462849395157068134321581279525777989770783031340186565051491889037929,625545331550389954319838836947805878873740956568209515492918815671311809282506926030689501888942841438442065349427819,72151925796941502243179485251699251325251153099305776056648449279744457326760149498110504907734993593303031726700,36030132861737791292588981417232516676328810937042105620533769288237488689614471187742042551247675005664948282476744373551936,9101175952356189843931017564658420369645643293793144856223895212691413944320594231967442908880316357085872961,9101175952356189843931017564658420369645643293793144856223895212691413944320594231967442908880316357085872962,315254232085266466592862830961138308811828857332462849395157068134321580744291548371363065648157881674475644913828675,38483182627596004222761576045060828712381452311091656420307259293740427336949651900801155474628647665340459893572,38483182627596004222761576045060828712381452311091656420307259293740427336949652630938185808114489784416793117636,109644487562831275092166568103861861454810325652371720875721230240858143376996018050505469306104562673,315254232085266466592862830961138308811828857332462849395157068134321580744291548371281936009743275118902636244485106,38483182627598191940741679765209714382709258541868452512298848667410456287778222828152484332379505409806047495155,75909593929379635407802654206562123868284059578474630253850523886652250396805408556532631152017684079068636627957,330047522103732358644614135,1514050965836906585439569257810090686432554426010900423193454609158101013892494671944140703652154272573720317879710467644528397501439]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 7136115653986349811293466613236414982227818843073183290110145732945811701844374293352470215053792062249231537407155644250725620132400841317210025754823218887339429709685938777327948019027913686959274394207042342049939450155474986521085070918055849710334632898373291999484355600397326673309280546192542620795568933121490043847166279853519275520121288812648049210429706418905246737491135243319728191164666845677845199771894420361693607651935146980441705011261263002016254522546063617112565003242139169131240238384502035705793955668617015555256831536659504155091213226906086067048940066373549113620420305094889524284756999192873426296877672289094989537816783235978248147940051530588554832750214889925735226820123336023232332751568937860737289150045745691834685183220716134011301699273421157941625625058769224350926598142854871612150591941317200029431568629033540104555026286405871462600276180645814857258887601445449894390102311551574190576662645909828762649816277488878531950579496383604589277505766902554704097019768258067448553347703413034559003763813225449126711694244427230379792237324433644803260657763449167439198485565660403700934972764998376366037053012616013121321820072111847813495968806447747095719888825163346401909346013767564950974193414824095702794017240884832206786142547798783398801975029108986316521569641788066646836987622484518270605159690424627863315556424033811409974052273304027873725926123577105593628467498010735981211689804967759757204554053104501957899229987759422533242534157541959521858034826193940430814130098952440205533168206869760994268790781234198800852949220502655451421960560104337454919449061541785996661516126282379672845795968002529217053339890669306375179315312949911757024785442166313324738160431659185606142440445511425867370800333717290076710428441060658304012680045380199314322597189339874473877227151007033983453950645067445905166498833444323560069844741966763099047151901779636700954502476502075839095751325967003410378510104831185221300572731741773851296603197624771723876822015899861086810017367670378677267083813277604466444950203109771584195142447256406409319973543936049017006473962357066281236302960511190101128487573341313921524846375652510540145666010165018851048180415146277643157147272365444495464523126829726299778002816283656877934096700679510011077796646506724448023612677109009072777553733948157010460790356990968733142220272171946435921499009027203526129732515280287719509891624213786796957214926650329055819668907119145820559213700347791138943398552570838860953451896976202337230779243099536740436362516228592613432029419152210718545831209724614342631554849007903491067205240277401387162035188393354187786060004502776610865864471082704559795868015675205096988289255969988715005018177458594284416436626115018420721387568290252055790359181192338171199411650392921386065741266716221790186050794837960524251463664068049100029645931130381122505587023542036668724410197361060685074177804855747137057072603363335491148548905168960831312470695645118506754347203756571260473844637587737886534710370200820733014951994202365224824834663270558051362302161235914866419019704859999886858328987171100624752)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2582562669242502894328732311233645025786605752598326383545078766573826376456421457798908877404313311084527767432024147175,4697654129345215359223825200961328648491972228902193064189908407502392503237584265999085504316347281727145365,74648475966303084302206532469979919609159614758080321892908900538298895389806003278929258473735701915,38483182627596004222761576045060828712381452311091656420307244326866642794358780313883226854356567766892474910109,72151925796941501976124067758994501866293704370254387090456184276146893052552409921799645921054837224455683556818,4697654129345215359223825201057658618492704215811942074496644056892774204274322664606774603639043860579075570,38483182627596004389643719826907457875461465549348041809091965340791312557771775353646523626181043253686986458611,189069651415897880157281953600149361492998127626340908830077381939914486034217184575351973173944499824032255191491359835462696211425855129080,13812289420693441255904655111117522346930124571622701731229164860232438754018212141329501026929247276280719699113966531716576020472971777096725874175]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 15634304343276483175262225961357802284348244595304359783146376269896860023797426333882117466655568569264715334923404051882174777750802919238438526694136833374668649509284785767062782110054120732255606426993301671619149648792321726036346646559647274895427721030850802209212733323540223896777394777216204230280869252260209203047395448145769995802770437816377125159989832150638215098165629660025837577256140102775569695463767355485143054967379331839173615920044305300539101440363171983666249662080130567250983432994478249240786829385353933345344074432535648459133815631320578468185998806712188294719339246631765817402544091790470902179141156833269972561150482693439948267176919321139460627762531719639710410867505081298376684970193784984095884292364477740421634090324051828442288544259718702750887346934063398216660786092520772180480438553524442117385532357096787002411859421301372359920214527043033041684178386909629993463582895686870404547445300330785068577121614726874618228525381376167045422105984640579644499274837154309826431848798699949337706789857131096385288674476065907872837103362835273013168741649830496264061986361792177389312995141226449331227030576294658298840882264936156487233960883424275286049065247801603812703848742326274014592000762993135271273825049013124879945242046988555964270313552328875500944322756425845944693554412571655403064718020842444145920072720138289792684208593664012266007843855356024720293534522352557388176055898064991752528760834854562012616550795611743342012418205443954677618726114261636988151423081003315184109434914167948690516060180120871314648772966455949247715340000261128317855621884594944835327207890889071220394584878052202505399934482011699432053080144496831195207634276379747391541118681708744361678876323392147755555970640640406954444453315054513481417170214741892354257612077477717637652664529803846700994875743038363175052281689693474581115139134934590437990962090471930233126580138934970567759828719656233819094111247857714859888947866375949088391506316133255327184286121711468702858751507057388417454626482777453077753286577267167021776496536716380234936126679456493961295546881866746051304010421828751383988777597671382674479118147963779085210463383869289774570445789732723248782131253619469309994335121088087748828840019065509798345260896212026948096965577450110281371415091024753217395161257390297449734257753087219235439384153389194980962117176822739914333509686249624602758020512891493218615041383740418254730509765531390935611336871003782946409063618657917522591120893787629273157973191323356003518079893077669684568129134988763648960148288991382142796947223668326759001059943298162827405352498384286031547484913437601359048582674156073701317794987808315655280336632747559915632300492255288627314487369405071063907467554797091949343191425971123785909016027142997204595616412330612357066119584141056990770588815005)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [315254232085266466592862830962631371331617357698710483394054769849015229159898226947981436262914545951546369391052341,4697654129345215359223825200813093965889429254379588776921073093178900813799219174102367755834236862212458040,315254232085266466592862830962631371294561174492655235662626961393019622776146754104092345966661836281624823494460985,38483182627596004222761576045060828712382887928256618906685287623229282967495986432245356070934166268644914480698,315254232085266466592862830961138308811840617908278222083565876224461159720470681730023942477322114378589462084044347,2582562669242502894328732311233645025786598341904615195308571657908177191483204574028063429193787775012330952293806622268,315254232085266466592862830961138308811840617908278222083565876224461159720465237212153296593589528842173955935684158,38483182627596004222761576045243087320754071984695994719691010675520534296494906204289533447783845871420067399231,315254232085266466592862830961138308811840617908278222083565876209494285935906298828031768930725324108702052209772096,38483182627596004222761576046275152413590258181496406281026554927697486398926143945546974151571179168059902510657,315254232085266466592862830962631371331617357698683515219864832603190351369965294530555274204812677211165949037758019,573444107586085859280252099738483718077722682594231210265703620226168726107705403391430114343105413105274,43384380514529306809113770821961833133764843821530222551217322316585036412272389306142299476726107393495723350870836845332093,21156353386434583930521326367233295527001257471922527361926951315906057932214867987852204652340918813402266959368117255521918,38483182627596004222761576045060828712381452311091656420527962596867941362066665640743557285729775419142137038563,315254232085266466592862830961138308811840617908278222083565876209494285935906310791083730990132181690492313021826802,573444107586085859280252099708629634507986968524324029263931915361453448193139712793934272401502814455694,38483182627596004222761576045060828712381452311091656420307256300585074083260475419723942713881004705385768142737,4697654129345215404044088389617349773220101637719398016840836276862408212618037879069786168979325289532344210,4697654129345215395893955191333766281246170885985426928967195850114386656307148228555292387617497702285297555,573444107586085864750929243035503231448213567789401573543271247285328982675575886876303513147630732560276,573444107586085861766989824576783710042389182779636840305561823588405574598789214913290851503059490686869,573444107586085864751232799886683426064447465773941324890981658258445888049960007661246993974157199394710,573444107586085859280252099739388564873416773405357233142698004103972001486513545609290139337632837126039,4697654129345215404044088389617349773220101637719398016840836276862408212618037879069786168979325289532344216,4697654129345215395893955191333766281246170885985426928967195850114386656307148228555292387617497702285297561,573444107586085861766989824576783378515920078908476532940534342501242678032792025517346531072430479361946,5124467356060794499065057469774448271798360499998664148281473037264822414784091730651700118349464938036734297838106822555,573444107586085861766989824576783599614447634130616241349468027155998335381045660187105968902671909898140,573444107586085861766989824576783378704644643498273763847946404117144595598284261889655058739689527822237,573444107586085861766989824576783378515920078908476532940534342501242678032792025517346531072430479361951,573444107586085861766989824576783710042389182779636840305561823588405574598789214913290851503059490686880,573444107586085861766989824576785587317395509812987022559156362939328641300429645258433855709648364095393,4697654129345482414642313098729697162048959286452964575334238027398687662613775104823544431149010663264864162,573444107586085863258959533806143526080594378571078761650836479548041487702437590866584459940272036497315,573444107586085859280252099739388564873416773405357233142698004103972001486513545609290139337632837126052,573444107586085859280252099739388564873416773405357233142698004103972001486513545609290139337632837126053,4697654129345215395891468453608928886432528382679923809667398013775989385630601950075384331225762904643061670,573444107586085859280252099710440321465560166515085112333912017542954901696495579288123980716188952020903,573444107586085861766989824576783378515920078908476532940534342501242678032792025517346531072430479361960,315254232085266466592862830964620725081998404566664252112602958372694143204056826921445280469956709755539062152873930,315254232085266466592862830961138308811828857332462849395157068134321580744291548371363065648157881674495436123129803,4697654129345215359223825200864980582001810066627119955442187378224932948461225292197558626698612013554321385,38483182627596004222761576045485920927758828065809366674982425945566844231685923578762793230630677074279886079986,11988294964886315202832216248417011627957920489410780057306286278341128080398081945326336614387314701589163423267565612408680132102707707106964916223]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 371046025658580933593283849894324537802137029873181745339798169112338388205950768440972104706440527713007632555511477624108736379488610587340122033788139023528505119395091794719575595965582101516720679773800771494237307083790125813129180830000380092286937757715015681723824308917248184298245346640743281788227487862710517208276189460007643763861531899783188595502936396096365347509129483545441845799401644183842987846594351397343249280103707976718746094317642771554808113215905603188501789560717488958392766363992848577848598006969450944907838083638095586859510667359020103167074177279503588346556140986125939089587670318896066424391040235892498545474807523411085812851811342611652078496095395957460538753620351715605201744591985426888999609842611888258265673040849874516526283807345900113923662306715674583949540239544117114089500615138490964227953571552615447635676604322495926732143047846144509665222693587224800044482893579352224525790078080244769864085090116677152283171412749119752678576811665372048983841511376178993275803397945448387877885235980665130908370378576927036956977051371210949666718912209904671865563705097197696485496615739557725461265692215564550592600700290144972455988924239947879362020703934129489253595409258919970033531041602832139651859961356805541707471003867440953138219760575644426821151421050902963258508806001562318192185039024534823370054773953531660339271669824260317518755336028872796715692499816167372410941106670547478250973868739536504938117247247707464149546132162474488075112030478312109653453125455568635181613581913115922778306801109129529574741256933930613856984673550179773728146871310198250981492862790032430716651459040897582015189546817006023953605005051692241140659660760664945306168889941881979430867689311064779325435128662591302193412820146932066422147979441952710132748219310023985784352050272898072561541938890020369449284980914896027062832009621099793606471204340463683948818287055462432377850852711896458756454734954299151054902090690545743731795865225121007997159591826747194324202268838904272091164238971419636624364677356988705722058148063883544179605151871934652925776961115677111335429205943906377036948226305850738258436522769657950382978421983868693645581523214152194884792339322403713508114434293199023468315439945750073834741378103802011756540583446400803732612629676555570801228271829810444681076949323534001654551973449698980853648032452306562183145546613599798410012034186893520067206137541495903775812428825213652616644860339615704683901105349322146219943670104102176063712944774725894902319067549731110844845266563316275350279722685886254185667598941348926421775313464253611206965179428411224353660777251456094639824256114578709134424731115131590504046420409987776183001706989517507134812829767260306498329064200419335469686308956287659090616698990806033966077883800224139985122806927342836815483649418231245261707298663930402769109961231340426257533057903544661440630576220741970224623825446728046375219556383687982924590046036884647309)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [315254232085266466592862830961138308811841522533975388616342622872781540094778009985218368823768714731998018485209205,17363644250171410975505425225271498,70000501414317121494171398890213511026343353134673919012688646629370201106849235080215087831278799270,30507051717676777895601103960852903,1366734840804053956536848591323131523090856,573444107586085859280252099710440321465560166515085112333912017542954901696495579288123980716188952021418,4697654129345215395891468453608899938189120526073033537546589227789428368530811932109063165067141460757957035,2582562669242502914486982371029246508360026839447391324786694142003150163900063273177059085469030781945402456546501315060,573444107586085859280252099708629082327827786746593826349167325784609904640431355467988309796889265555966,5124467356060794516986843162784113286042576558864837498643417342941395265761199602379917999749767688637684298006923430399]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1522920372909027405522855389850344110674797595355517171225612338696633750889013493222475283522486325791090214455047225039789455306517850421703823004181184613314487787200427376147251640532218207504518360483009632074426344749331860850655166892356157868280411816680635909859079398085874061134572337657231507512797497053685446555515049696172856972161662109726161645529710036655484552232214772657125052183547449611155573428030216585544013617582309233206849755292122715970687056931083856152714838518973259705186575196192700616507457178641942263910802180205958619299945500489706230320593890001525870519409021896730454176034526538557384131060679171594688098078088120942505036121456121126390741421381679417097306479513357106766354060522372850127407814039883683757460624533846841581906182554925658246859046150707170347426525423599749945808677826602712161416734581273051198207363378311568726269376468257587795675259645250005057704740788667844962141842389286055404890681090840404068839724837820092287694676639817407616264612642808338730812384651730069731113491104712140257684507228612434805503487057135767719680158108504479004838022198540218260904072284934424924040036684333330362338666310296181555492326578342664036684604385882663055137563445446159564255897066760666507291182006255751190143391124672770702801154643480287270372207028522989027927844561110115772406059026776428338300753795598730926110139403237364576530978169939626428197722787871198698626867970970255436733992586413578566286251755850749215004216096563833223452068182147804483200908793823488974073527259344484350628352189703012222307720182323105054188828624083581786841449711403835597172595404167741959444693050801940688976395831342887947940672889777166539899960113565073006604572811408662568287296150861819545858803193059639603289099517510757448587477143610166776215816872914999511552546720583106441727807255360237091877805438744466241093674365458499318605643573798007269197540616248030380442760882912859662214496170781210453577466634246307176478260488508028374129363698136765749161851542578389944155478596775599476200925572439215651452226338562408475601306356943049607107042175608131888862392455024005725642539326599239574909591008517907945764462168045545266387667629653548554715789383869856787564616960564486310892674676336828222246992116048647449762468795263988028253661724746348909735649262766874522818429867267554631471554541116015991654398237207563678932651742728626391759648683477788774713936514388563155744370882476548767094427415411746702033001430700732703322718465638083532347488933121750452752278170659916354741505998839011567794335200458575534430157857049210938258782223752994072290730775299470624495962920671881292480718168090947753072310849877363490369352923979355557570878006311247699279246110078218274936788277613943579663306315777727987753680801910511110829646928972505321236778762899004183698473628)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [8544983082802382994893969591090516482707928849447499879478594559249292127299898926871307823991456]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 161 s29 18944 (Replay.Compact.unpack 161 18944 2968995699451531957201737952660662714086685619218565356825968404056598755843084984679674837694955112182697582695921891480022284495583673544279837219358677628730061994839598420560534931162260004371769795940530601023987693080942828711305853578982757883323941836335293642250239149415815890543052446741325560606581145809628963832830692493435950670859878985867255500834348733281817849046946311416321902024933394953055856368454433425451768347040665507405722864310131997953994417762999721756696910448483052055249912082888788895539654767997323009705443077517213847897438885601589316577291266835363177989848857798399130156598349755033855829394698707359257892888820209892072606639108986138678187481466784555784025684644077016655445018680097106675756064918759060121377066489182420799593278414688419452242699490506048217693002709624375463864795179285912682905328281024632502913922685802269829319374033422677960849890741084)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 148362148299040810202755231358236351321144196158684388732381064605344519684104 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))))))) 19104
  rw [show get s30 19104 = 148362148299040810202755231358236351321144196158684388732381064605344519684104 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 148362148299040810202755231358236351321144196158684388732381064605344519684104)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b104 : f 104 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false)
    (b128 : f 128 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 257 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 148362148299040810202755231358236351321144196158684388732381064605344519684104 < 2^257 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 257, (148362148299040810202755231358236351321144196158684388732381064605344519684104 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=208 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=254 ∨ z.val=256 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b48,b49,b56,b61,b62,b63,b65,b76,b77,b86,b104,b112,b113,b120,b125,b127,b128] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
    exact eq.mpr (j8.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b104 : total t p u 104 = false := by
    have eq : total t p u 104 = true ↔ (∃ i, q i = (fun h : Fin 6 => (39 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 39 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 39 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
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
  have b128 : total t p u 128 = false := by
    have eq : total t p u 128 = true ↔ (∃ i, q i = (fun h : Fin 6 => (63 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 63 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 63 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b48 b49 b56 b61 b62 b63 b65 b76 b77 b86 b104 b112 b113 b120 b125 b127 b128
