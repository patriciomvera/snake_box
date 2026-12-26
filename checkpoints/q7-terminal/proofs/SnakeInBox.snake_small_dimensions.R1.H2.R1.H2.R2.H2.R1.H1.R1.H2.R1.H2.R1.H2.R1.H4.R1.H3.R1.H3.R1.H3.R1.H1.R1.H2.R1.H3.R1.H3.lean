import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72020360470531) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4399639) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 11545744547843)) (.fork (leaf 37934023614467) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 21441080778755) (leaf 21441483431939))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 653673446877058986332691415044)) (.fork (leaf 653673446876986924340606976004) (.fork (leaf 4227337) (leaf 4342025)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 24740152582149) (leaf 24740957921293)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24740957888517) (leaf 663578176264681548157429039108)) (.fork (leaf 4342029) (leaf 25839664226311))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 4260111)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 46730922074117)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 683387635040142859982382211090)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 31339638366229)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4342037) (.fork (leaf 688339998553290462583100424198) (leaf 4260119))))) (.fork (.fork (.fork (leaf 84114317418505) (leaf 48932092846089)) (.fork (leaf 35737953378329) (.fork (leaf 85214231765019) (leaf 85218258296859)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236557) (leaf 51129505521691))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4292893)) (.fork (leaf 4325661) (.fork (leaf 34636831121435) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 723006552590849304252500951044) (leaf 4358437))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)))) (.fork (.fork (leaf 4260135) (leaf 57728185999399)) (.fork (leaf 31338833158153) (.fork (leaf 57728185999397) (leaf 57727112224777)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 58827026571307)))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 95110776053797) (leaf 95110776053773)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95110776004621) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 4309293))))) (.fork (.fork (.fork (leaf 4358445) (leaf 61026049810471)) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585063)))) (.fork (.fork (leaf 61026049777679) (leaf 61027123585039)) (.fork (leaf 96214717030447) (.fork (leaf 747768376060022817247728025614) (leaf 747768374289135386171611070478)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4210995)))) (.fork (.fork (leaf 64325255864341) (leaf 99509627953173)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4243765)) (.fork (leaf 100609542250547) (leaf 35738356228151))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 772530199529254877038446444568) (.fork (leaf 4227385) (leaf 4260153)))) (.fork (.fork (leaf 4374841) (leaf 67624193450011)) (.fork (leaf 32439015923739) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4211007)) (.fork (leaf 4358463) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 802244385921482852506127581188) (leaf 802244386511814693861076803650))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4342085)) (.fork (leaf 62128917192721) (.fork (leaf 70926084087889) (leaf 63227757764691)))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4211027)) (.fork (leaf 4342099) (.fork (leaf 64327135158293) (leaf 841863304062557166928214392852)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (leaf 4342101))) (.fork (.fork (leaf 52232641470535) (leaf 846815667870933741150711365654)) (.fork (leaf 53332690018391) (.fork (leaf 53332287348821) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 52233044189211)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 53332555767837)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 53332690001951) (leaf 53332690051153))) (.fork (.fork (leaf 53332555800657) (leaf 53332555735073)) (.fork (leaf 53332287299617) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801751228515) (leaf 124802288099427)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124801348558915) (leaf 124801751244899)) (.fork (leaf 124802288115811) (leaf 124801482776643))) (.fork (.fork (leaf 124801751212099) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 64328209031205)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4391269)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 61029808365607)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227497) (leaf 891386950410702958152473182248)))) (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 4358505) (leaf 4391273))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801067)) (.fork (leaf 67627146567723) (.fork (leaf 62129722712109) (leaf 68727060930605)))) (.fork (.fork (leaf 68726792429613) (leaf 69826572574827)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897071)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 906244044492244896076461097006)) (.fork (leaf 4211055) (leaf 4260207))) (.fork (.fork (leaf 62129856913489) (leaf 70926084186193)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))))) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 67627817787491)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64329148555347) (leaf 64329148555315)) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (.fork (leaf 68727329415221) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076))))) (.fork (.fork (.fork (leaf 4243829) (leaf 926053502972490749277473914934)) (.fork (leaf 4260215) (.fork (leaf 4301323) (leaf 69827377979507)))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997098901619) (leaf 137997098901611)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757))))) (.fork (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 70927023824959) (.fork (leaf 69827243663423) (leaf 4235779)))) (.fork (.fork (leaf 70927023841393) (leaf 70927023743041)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 83022322917507)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 4473223) (.fork (leaf 4571527) (leaf 84122371432583))))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 88520954880137)) (.fork (leaf 119310501748873) (.fork (leaf 128106594902153) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 131405532487823) (leaf 4456847))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389)))) (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 88520954929177) (leaf 119307817394325)) (.fork (leaf 88520954912793) (.fork (leaf 101715631349897) (leaf 119309428072601)))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571545) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 121506840682651))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 87421577519247)))) (.fork (.fork (leaf 88521357598865) (leaf 88521223381137)) (.fork (leaf 1030033819615609698666218127392) (.fork (leaf 4489633) (leaf 4522401)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903)))) (.fork (.fork (leaf 127005875298439) (leaf 1044890912811712427400822308902)) (.fork (leaf 101717107876007) (.fork (leaf 4456871) (leaf 4571559)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318121824393) (leaf 128104447402121)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4555179)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 97318390276241) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 134702322573461) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836))))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555189) (leaf 4571573)) (.fork (leaf 100617327796375) (.fork (leaf 135801968418967) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (leaf 4522423)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269)))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (.fork (leaf 101716973658265) (leaf 136901614280873)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 138001528610971) (leaf 103916399665325))) (.fork (.fork (leaf 105015911309487) (leaf 140200551866551)) (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 114912724066501) (leaf 121510330736837)))) (.fork (.fork (leaf 4473285) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 122609976598727) (leaf 4407751)))) (.fork (.fork (leaf 128107132035209) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 136904835801289) (leaf 4424137))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4489675)))) (.fork (.fork (leaf 4538827) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (leaf 4489677))) (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 113813078204559) (.fork (leaf 131405532684431) (leaf 1143928535577245169356555534414))))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143928535577249675705230868558) (leaf 4407759)))) (.fork (.fork (leaf 4489679) (leaf 4506063)) (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 133605092925651)) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242))) (.fork (.fork (leaf 1153826010967304756176192946258) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4587987))))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158785629363652716749034913940) (.fork (leaf 136905641107669) (leaf 4424149)))) (.fork (.fork (leaf 4522453) (leaf 4538837)) (.fork (leaf 4587989) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109, 97, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)) (.fork (leaf 1163737994057491022557568614550) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (leaf 4522455)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 121510733439131) (.fork (leaf 121510733373595) (leaf 138003542139035)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122610245066907) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 121510733455565))) (.fork (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (.fork (leaf 4489693) (leaf 4587997))))) (.fork (.fork (.fork (leaf 122610245099727) (leaf 140202699579599)) (.fork (leaf 4563499) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 1198399711211152762293703704676)) (.fork (leaf 4440549) (leaf 4555237))) (.fork (.fork (leaf 4588005) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136904835670185)))) (.fork (.fork (leaf 131407546245347) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 130307900154029) (leaf 130307497500845)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773485263) (leaf 140203773452495)) (.fork (leaf 140203773255855) (leaf 4530727))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716307)) (.fork (leaf 134706483716275) (.fork (leaf 136905641320661) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 134706483601589) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268)))) (.fork (.fork (leaf 141304224751861) (leaf 4588021)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204444672215)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775308983)) (.fork (leaf 135805995245751) (.fork (leaf 140204310192311) (leaf 141304358969591)))) (.fork (.fork (leaf 136905775554793) (leaf 141303956300009)) (.fork (leaf 141303956185305) (.fork (leaf 141303956185273) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 141304358985967) (.fork (leaf 141304358985951) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349))))) (.fork (.fork (.fork (leaf 1564735) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051)))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (leaf 1925227))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543))))) (.fork (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 117107719839761) (leaf 118207231483921)))) (.fork (.fork (leaf 137998441078801) (leaf 98416558759961)) (.fork (leaf 99516070404121) (.fork (leaf 118207768354841) (leaf 118209513185331)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 42 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 24 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 42 (by decide)),(uniqueC h sub rfl (by decide) 24 42 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138000722780211) (leaf 117110135758901)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 138003004481621)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11275427880) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12886040640) (leaf 548875)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825564750) (.fork (leaf 14228217940) (leaf 9866182672)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩,⟨(jointC h 4 1 32 0 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 1 41 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 11275493416) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 13422977096) (.fork (leaf 11274616867) (leaf 11275624488)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12886237248) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825761358) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 105564391079976) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 98967723868206) (leaf 105564793733166)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩,⟨(jointC h 19 0 32 1 (by decide)),⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩,⟨(jointC h 19 0 42 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 112163071557696) (.fork (leaf 113262583201856) (leaf 116561118134336)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 37 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117660629778496) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 116562057658446) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2433163)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 0 42 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 42 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 41 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2891787) (leaf 3022859))) (.fork (.fork (leaf 3022987) (leaf 3121291)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481739))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3596427)) (.fork (leaf 3743883) (.fork (leaf 3776523) (leaf 3776651)))) (.fork (.fork (leaf 3793035) (leaf 3842187)) (.fork (leaf 4137099) (.fork (leaf 19932512272) (leaf 20200947728)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 1 61 0 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 26 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 1 41 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543125008) (leaf 24764350480)) (.fork (leaf 25569656848) (leaf 26106527760))) (.fork (.fork (leaf 27448705040) (leaf 28925100048)) (.fork (leaf 29327753232) (.fork (leaf 29461970960) (leaf 30669930512))))) (.fork (.fork (.fork (leaf 30938365968) (leaf 33891155984)) (.fork (leaf 2629779) (.fork (leaf 3350675) (leaf 3481747)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 4137107) (.fork (leaf 2236451) (leaf 2236579)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 1 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩,⟨(endpointC h 7 0 25 1 (by decide)),⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 59 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481763))))) (.fork (.fork (.fork (leaf 3580067) (leaf 3596451)) (.fork (leaf 3743907) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 3842211) (leaf 4136995)) (.fork (leaf 4137123) (.fork (leaf 18322096168) (leaf 19932708904)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩,⟨(endpointC h 16 1 35 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 41 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543321640) (leaf 23690805288)) (.fork (leaf 24764547112) (.fork (leaf 25569853480) (leaf 26912030760)))) (.fork (.fork (leaf 30670127144) (leaf 30938562600)) (.fork (leaf 33891352616) (.fork (leaf 18322145326) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 24764596270)) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 28522692654)))) (.fork (.fork (leaf 30938611758) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 22885597236)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 47 0 (by decide))⟩,⟨(endpointC h 19 0 55 0 (by decide)),⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 35 1 (by decide)),(endpointC h 19 0 37 1 (by decide))⟩,⟨(endpointC h 19 0 59 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 61 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25569951796) (leaf 26106822708))) (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 30670225460) (leaf 30938660916))))) (.fork (.fork (.fork (leaf 31609749556) (leaf 33891450932)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 20738211904)))) (.fork (.fork (leaf 21543518272) (leaf 23691001920)) (.fork (leaf 24764743744) (.fork (leaf 25570050112) (leaf 26106921024)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 1 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 42 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 28522840128) (leaf 29328146496))) (.fork (.fork (leaf 29462364224) (leaf 30670323776)) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 33891549248))))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2793539)) (.fork (leaf 2809923) (.fork (leaf 2891843) (leaf 3022915)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩,⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 26 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 37 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩,⟨(endpointC h 32 0 42 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121219) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350723))) (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3580099) (.fork (leaf 3596483) (leaf 3743811))))) (.fork (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 3792963) (leaf 3842243)))) (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 18322358344) (.fork (leaf 19932971080) (leaf 20335624264)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 1 26 1 (by decide)),(endpointC h 32 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 0 38 1 (by decide)),(endpointC h 32 1 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738277448) (leaf 21543583816)) (.fork (leaf 23691067464) (.fork (leaf 24764809288) (leaf 25570115656)))) (.fork (.fork (leaf 26106986568) (leaf 26912292936)) (.fork (leaf 27449163848) (.fork (leaf 28522905672) (leaf 28925558856))))) (.fork (.fork (.fork (leaf 29328212040) (leaf 30938824776)) (.fork (leaf 31073042504) (.fork (leaf 31609913416) (leaf 33891614792)))) (.fork (.fork (leaf 34294267976) (leaf 18322391116)) (.fork (leaf 21543616588) (.fork (leaf 24764842060) (leaf 25570148428)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 47 0 (by decide)),⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 1 1 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩,⟨(endpointC h 35 0 11 1 (by decide)),⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 35 0 38 1 (by decide)),⟨(endpointC h 35 0 42 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 62 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912325708) (leaf 28522938444)) (.fork (leaf 28925591628) (leaf 30670422092))) (.fork (.fork (leaf 33891647564) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 24764858446))))) (.fork (.fork (.fork (leaf 25570164814) (leaf 27449213006)) (.fork (leaf 28522954830) (.fork (leaf 29328261198) (leaf 30670438478)))) (.fork (.fork (leaf 30938873934) (leaf 33891663950)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩,⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764907604) (leaf 25570213972)) (.fork (leaf 26912391252) (leaf 28523003988))) (.fork (.fork (leaf 30670487636) (leaf 30938923092)) (.fork (leaf 18322473046) (.fork (leaf 21543698518) (leaf 24764923990))))) (.fork (.fork (.fork (leaf 25570230358) (leaf 26912407638)) (.fork (leaf 30938939478) (.fork (leaf 46843117578) (leaf 8176315)))) (.fork (.fork (leaf 8471527) (leaf 8766475)) (.fork (leaf 9061423) (.fork (leaf 47380054034) (leaf 76781609667)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 35 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),⟨(missingC h 4 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 1 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 1 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 1 (by decide) (by decide)),⟨(missingC h 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9667705) (leaf 9962653)) (.fork (leaf 10257601) (leaf 10552549))) (.fork (.fork (leaf 10847497) (leaf 48185458718)) (.fork (leaf 91413127887) (.fork (leaf 11453779) (leaf 48453926946))))) (.fork (.fork (.fork (leaf 96379790035) (leaf 48588161060)) (.fork (leaf 12060061) (.fork (leaf 98930238165) (leaf 48722395174)))) (.fork (.fork (leaf 12355009) (leaf 12371395)) (.fork (leaf 101346452183) (.fork (leaf 12649957) (leaf 12666343)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 2 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 2 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 2 (by decide) (by decide)),(missingC h 14 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 3 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 3 (by decide) (by decide)),(missingC h 16 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 4 (by decide)),(missingC h 17 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 4 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide)),(missingC h 18 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 5 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 5 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48990863402) (leaf 12961291)) (.fork (leaf 106178880219) (.fork (leaf 106313114331) (leaf 13256239)))) (.fork (.fork (leaf 13272625) (leaf 13551187)) (.fork (leaf 13567573) (.fork (leaf 49393565744) (leaf 113561756385))))) (.fork (.fork (.fork (leaf 113695990497) (leaf 14157469)) (.fork (leaf 14173855) (.fork (leaf 14452417) (leaf 14468803)))) (.fork (.fork (leaf 14747365) (leaf 14763751)) (.fork (leaf 15042313) (.fork (leaf 15058699) (leaf 50064736314)))))) :=
  ⟨⟨⟨⟨(missingC h 20 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 5 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 6 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 5 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 6 (by decide) (by decide)),⟨(missingC h 23 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 7 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 6 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 7 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 7 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 6 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 7 (by decide) (by decide)),(missingC h 28 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125777060587) (leaf 125911294699)) (.fork (leaf 15648595) (leaf 15664981))) (.fork (.fork (leaf 15943543) (leaf 15959929)) (.fork (leaf 16238491) (.fork (leaf 16254877) (leaf 50601672770))))) (.fork (.fork (.fork (leaf 135576150771) (leaf 135710384883)) (.fork (leaf 16844773) (.fork (leaf 16861159) (leaf 50870140998)))) (.fork (.fork (leaf 17139721) (leaf 17156107)) (.fork (leaf 140542812919) (.fork (leaf 51004375112) (leaf 142959026937)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 7 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 8 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 8 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 8 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 8 (by decide) (by decide)),(missingC h 32 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 9 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 8 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 9 (by decide) (by decide)),(missingC h 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 9 (by decide)),⟨(missingC h 35 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 35 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 143093261049) (leaf 17746003)) (.fork (leaf 17762389) (.fork (leaf 18040951) (leaf 18057337)))) (.fork (.fork (leaf 18335899) (leaf 18352285)) (.fork (leaf 18630847) (.fork (leaf 18647233) (leaf 51675545682))))) (.fork (.fork (.fork (leaf 18942181) (leaf 155174331139)) (.fork (leaf 19237129) (.fork (leaf 19532077) (leaf 52078248024)))) (.fork (.fork (leaf 19827025) (leaf 162557207305)) (.fork (leaf 52212482138) (.fork (leaf 164973421323) (leaf 165107655435)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 35 10 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 10 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 10 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 10 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 10 (by decide) (by decide)),(missingC h 40 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 10 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 10 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 10 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 10 (by decide) (by decide)),(missingC h 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 10 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 11 (by decide))⟩,⟨(missingC h 44 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 11 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 12 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52346716252) (leaf 167523869453)) (.fork (leaf 167658103565) (leaf 20744641))) (.fork (.fork (leaf 20761027) (leaf 21039589)) (.fork (leaf 21055975) (.fork (leaf 21334537) (leaf 21350923))))) (.fork (.fork (.fork (leaf 52883652708) (leaf 177322959637)) (.fork (leaf 177457193749) (.fork (leaf 21940819) (leaf 21957205)))) (.fork (.fork (leaf 53152120936) (leaf 22235767)) (.fork (leaf 22252153) (.fork (leaf 182289621785) (leaf 53286355050)))))) :=
  ⟨⟨⟨⟨(missingC h 45 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 12 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 13 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 12 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 12 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 13 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 49 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 13 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 51 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide)),(missingC h 52 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 184705835803) (leaf 184840069915)) (.fork (leaf 53420589164) (.fork (leaf 187256283933) (leaf 187390518045)))) (.fork (.fork (leaf 53554823278) (leaf 23169769)) (.fork (leaf 189806732063) (.fork (leaf 23464717) (leaf 53823291506))))) (.fork (.fork (.fork (leaf 194773394211) (leaf 24070999)) (.fork (leaf 54091759734) (.fork (leaf 199740056359) (leaf 24677281)))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 14 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide))⟩,⟨(missingC h 53 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 15 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide))⟩⟩⟩,⟨⟨(missingC h 54 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide)),(missingC h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide))⟩,⟨(missingC h 58 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72020360470531) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4399639) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 11545744547843)) (.fork (leaf 37934023614467) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 21441080778755) (leaf 21441483431939))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 653673446877058986332691415044)) (.fork (leaf 653673446876986924340606976004) (.fork (leaf 4227337) (leaf 4342025)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 24740152582149) (leaf 24740957921293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24740957888517) (leaf 663578176264681548157429039108)) (.fork (leaf 4342029) (leaf 25839664226311))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 4260111)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 46730922074117)))))) (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 683387635040142859982382211090)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 31339638366229)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4342037) (.fork (leaf 688339998553290462583100424198) (leaf 4260119))))) (.fork (.fork (.fork (leaf 84114317418505) (leaf 48932092846089)) (.fork (leaf 35737953378329) (.fork (leaf 85214231765019) (leaf 85218258296859)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236557) (leaf 51129505521691))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4292893)) (.fork (leaf 4325661) (.fork (leaf 34636831121435) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 723006552590849304252500951044) (leaf 4358437))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)))) (.fork (.fork (leaf 4260135) (leaf 57728185999399)) (.fork (leaf 31338833158153) (.fork (leaf 57728185999397) (leaf 57727112224777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 58827026571307)))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 95110776053797) (leaf 95110776053773)))))) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95110776004621) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 4309293))))) (.fork (.fork (.fork (leaf 4358445) (leaf 61026049810471)) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585063)))) (.fork (.fork (leaf 61026049777679) (leaf 61027123585039)) (.fork (leaf 96214717030447) (.fork (leaf 747768376060022817247728025614) (leaf 747768374289135386171611070478))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4210995)))) (.fork (.fork (leaf 64325255864341) (leaf 99509627953173)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)))))) (.fork (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4243765)) (.fork (leaf 100609542250547) (leaf 35738356228151))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 772530199529254877038446444568) (.fork (leaf 4227385) (leaf 4260153)))) (.fork (.fork (leaf 4374841) (leaf 67624193450011)) (.fork (leaf 32439015923739) (.fork (leaf 67623924949019) (leaf 67623924883483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4211007)) (.fork (leaf 4358463) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 802244385921482852506127581188) (leaf 802244386511814693861076803650))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4342085)) (.fork (leaf 62128917192721) (.fork (leaf 70926084087889) (leaf 63227757764691)))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4211027)) (.fork (leaf 4342099) (.fork (leaf 64327135158293) (leaf 841863304062557166928214392852)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (leaf 4342101))) (.fork (.fork (leaf 52232641470535) (leaf 846815667870933741150711365654)) (.fork (leaf 53332690018391) (.fork (leaf 53332287348821) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 52233044189211)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 53332690001951) (leaf 53332690051153))) (.fork (.fork (leaf 53332555800657) (leaf 53332555735073)) (.fork (leaf 53332287299617) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801751228515) (leaf 124802288099427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801348558915) (leaf 124801751244899)) (.fork (leaf 124802288115811) (leaf 124801482776643))) (.fork (.fork (leaf 124801751212099) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 64328209031205)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4391269)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 61029808365607)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227497) (leaf 891386950410702958152473182248)))) (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 4358505) (leaf 4391273))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801067)) (.fork (leaf 67627146567723) (.fork (leaf 62129722712109) (leaf 68727060930605)))) (.fork (.fork (leaf 68726792429613) (leaf 69826572574827)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897071)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 906244044492244896076461097006)) (.fork (leaf 4211055) (leaf 4260207))) (.fork (.fork (leaf 62129856913489) (leaf 70926084186193)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))))) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 64329148555347) (leaf 64329148555315)) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (.fork (leaf 68727329415221) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076))))) (.fork (.fork (.fork (leaf 4243829) (leaf 926053502972490749277473914934)) (.fork (leaf 4260215) (.fork (leaf 4301323) (leaf 69827377979507)))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997098901619) (leaf 137997098901611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757))))) (.fork (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 70927023824959) (.fork (leaf 69827243663423) (leaf 4235779)))) (.fork (.fork (leaf 70927023841393) (leaf 70927023743041)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))))) (.fork (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 83022322917507)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 4473223) (.fork (leaf 4571527) (leaf 84122371432583))))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))))) (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 88520954880137)) (.fork (leaf 119310501748873) (.fork (leaf 128106594902153) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 131405532487823) (leaf 4456847))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389)))) (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 88520954929177) (leaf 119307817394325)) (.fork (leaf 88520954912793) (.fork (leaf 101715631349897) (leaf 119309428072601)))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571545) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 121506840682651))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 87421577519247)))) (.fork (.fork (leaf 88521357598865) (leaf 88521223381137)) (.fork (leaf 1030033819615609698666218127392) (.fork (leaf 4489633) (leaf 4522401)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 100617059360903)))) (.fork (.fork (leaf 127005875298439) (leaf 1044890912811712427400822308902)) (.fork (leaf 101717107876007) (.fork (leaf 4456871) (leaf 4571559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318121824393) (leaf 128104447402121)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4555179)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))))) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765)))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 97318390276241) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 134702322573461) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836))))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))))) (.fork (.fork (.fork (.fork (leaf 4555189) (leaf 4571573)) (.fork (leaf 100617327796375) (.fork (leaf 135801968418967) (leaf 1084509830362490931463398277174)))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (leaf 4522423)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269)))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (.fork (leaf 101716973658265) (leaf 136901614280873))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 138001528610971) (leaf 103916399665325))) (.fork (.fork (leaf 105015911309487) (leaf 140200551866551)) (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))))) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 114912724066501) (leaf 121510330736837)))) (.fork (.fork (leaf 4473285) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 122609976598727) (leaf 4407751)))) (.fork (.fork (leaf 128107132035209) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 136904835801289) (leaf 4424137))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4489675)))) (.fork (.fork (leaf 4538827) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))))) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (leaf 4489677))) (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 113813078204559) (.fork (leaf 131405532684431) (leaf 1143928535577245169356555534414))))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143928535577249675705230868558) (leaf 4407759)))) (.fork (.fork (leaf 4489679) (leaf 4506063)) (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 133605092925651)) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242))) (.fork (.fork (leaf 1153826010967304756176192946258) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4587987))))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158785629363652716749034913940) (.fork (leaf 136905641107669) (leaf 4424149)))) (.fork (.fork (leaf 4522453) (leaf 4538837)) (.fork (leaf 4587989) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)))))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)) (.fork (leaf 1163737994057491022557568614550) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (leaf 4522455)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 121510733439131) (.fork (leaf 121510733373595) (leaf 138003542139035)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122610245066907) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 121510733455565))) (.fork (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (.fork (leaf 4489693) (leaf 4587997))))) (.fork (.fork (.fork (leaf 122610245099727) (leaf 140202699579599)) (.fork (leaf 4563499) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))))) (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 1198399711211152762293703704676)) (.fork (leaf 4440549) (leaf 4555237))) (.fork (.fork (leaf 4588005) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136904835670185)))) (.fork (.fork (leaf 131407546245347) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 130307900154029) (leaf 130307497500845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773485263) (leaf 140203773452495)) (.fork (leaf 140203773255855) (leaf 4530727))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716307)) (.fork (leaf 134706483716275) (.fork (leaf 136905641320661) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 134706483601589) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268)))) (.fork (.fork (leaf 141304224751861) (leaf 4588021)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204444672215)))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775308983)) (.fork (leaf 135805995245751) (.fork (leaf 140204310192311) (leaf 141304358969591)))) (.fork (.fork (leaf 136905775554793) (leaf 141303956300009)) (.fork (leaf 141303956185305) (.fork (leaf 141303956185273) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 141304358985967) (.fork (leaf 141304358985951) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4432411)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349))))) (.fork (.fork (.fork (leaf 1564735) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051)))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (leaf 1925227))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543))))) (.fork (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 117107719839761) (leaf 118207231483921)))) (.fork (.fork (leaf 137998441078801) (leaf 98416558759961)) (.fork (leaf 99516070404121) (.fork (leaf 118207768354841) (leaf 118209513185331)))))) (.fork (.fork (.fork (.fork (leaf 138000722780211) (leaf 117110135758901)) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 138003004481621)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11275427880) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12886040640) (leaf 548875)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825564750) (.fork (leaf 14228217940) (leaf 9866182672)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 11275493416) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 13422977096) (.fork (leaf 11274616867) (leaf 11275624488)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12886237248) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825761358) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 105564391079976) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 98967723868206) (leaf 105564793733166))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 112163071557696) (.fork (leaf 113262583201856) (leaf 116561118134336)))))) (.fork (.fork (.fork (.fork (leaf 117660629778496) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 116562057658446) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2433163)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2891787) (leaf 3022859))) (.fork (.fork (leaf 3022987) (leaf 3121291)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481739))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3596427)) (.fork (leaf 3743883) (.fork (leaf 3776523) (leaf 3776651)))) (.fork (.fork (leaf 3793035) (leaf 3842187)) (.fork (leaf 4137099) (.fork (leaf 19932512272) (leaf 20200947728)))))) (.fork (.fork (.fork (.fork (leaf 21543125008) (leaf 24764350480)) (.fork (leaf 25569656848) (leaf 26106527760))) (.fork (.fork (leaf 27448705040) (leaf 28925100048)) (.fork (leaf 29327753232) (.fork (leaf 29461970960) (leaf 30669930512))))) (.fork (.fork (.fork (leaf 30938365968) (leaf 33891155984)) (.fork (leaf 2629779) (.fork (leaf 3350675) (leaf 3481747)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 4137107) (.fork (leaf 2236451) (leaf 2236579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481763))))) (.fork (.fork (.fork (leaf 3580067) (leaf 3596451)) (.fork (leaf 3743907) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 3842211) (leaf 4136995)) (.fork (leaf 4137123) (.fork (leaf 18322096168) (leaf 19932708904)))))) (.fork (.fork (.fork (.fork (leaf 21543321640) (leaf 23690805288)) (.fork (leaf 24764547112) (.fork (leaf 25569853480) (leaf 26912030760)))) (.fork (.fork (leaf 30670127144) (leaf 30938562600)) (.fork (leaf 33891352616) (.fork (leaf 18322145326) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 24764596270)) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 28522692654)))) (.fork (.fork (leaf 30938611758) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 22885597236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25569951796) (leaf 26106822708))) (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 30670225460) (leaf 30938660916))))) (.fork (.fork (.fork (leaf 31609749556) (leaf 33891450932)) (.fork (leaf 18322292800) (.fork (leaf 19932905536) (leaf 20738211904)))) (.fork (.fork (leaf 21543518272) (leaf 23691001920)) (.fork (leaf 24764743744) (.fork (leaf 25570050112) (leaf 26106921024)))))) (.fork (.fork (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 28522840128) (leaf 29328146496))) (.fork (.fork (leaf 29462364224) (leaf 30670323776)) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 33891549248))))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2793539)) (.fork (leaf 2809923) (.fork (leaf 2891843) (leaf 3022915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3121219) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350723))) (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3580099) (.fork (leaf 3596483) (leaf 3743811))))) (.fork (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 3792963) (leaf 3842243)))) (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 18322358344) (.fork (leaf 19932971080) (leaf 20335624264)))))) (.fork (.fork (.fork (.fork (leaf 20738277448) (leaf 21543583816)) (.fork (leaf 23691067464) (.fork (leaf 24764809288) (leaf 25570115656)))) (.fork (.fork (leaf 26106986568) (leaf 26912292936)) (.fork (leaf 27449163848) (.fork (leaf 28522905672) (leaf 28925558856))))) (.fork (.fork (.fork (leaf 29328212040) (leaf 30938824776)) (.fork (leaf 31073042504) (.fork (leaf 31609913416) (leaf 33891614792)))) (.fork (.fork (leaf 34294267976) (leaf 18322391116)) (.fork (leaf 21543616588) (.fork (leaf 24764842060) (leaf 25570148428))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26912325708) (leaf 28522938444)) (.fork (leaf 28925591628) (leaf 30670422092))) (.fork (.fork (leaf 33891647564) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 24764858446))))) (.fork (.fork (.fork (leaf 25570164814) (leaf 27449213006)) (.fork (leaf 28522954830) (.fork (leaf 29328261198) (leaf 30670438478)))) (.fork (.fork (leaf 30938873934) (leaf 33891663950)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132)))))) (.fork (.fork (.fork (.fork (leaf 24764907604) (leaf 25570213972)) (.fork (leaf 26912391252) (leaf 28523003988))) (.fork (.fork (leaf 30670487636) (leaf 30938923092)) (.fork (leaf 18322473046) (.fork (leaf 21543698518) (leaf 24764923990))))) (.fork (.fork (.fork (leaf 25570230358) (leaf 26912407638)) (.fork (leaf 30938939478) (.fork (leaf 46843117578) (leaf 8176315)))) (.fork (.fork (leaf 8471527) (leaf 8766475)) (.fork (leaf 9061423) (.fork (leaf 47380054034) (leaf 76781609667))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9667705) (leaf 9962653)) (.fork (leaf 10257601) (leaf 10552549))) (.fork (.fork (leaf 10847497) (leaf 48185458718)) (.fork (leaf 91413127887) (.fork (leaf 11453779) (leaf 48453926946))))) (.fork (.fork (.fork (leaf 96379790035) (leaf 48588161060)) (.fork (leaf 12060061) (.fork (leaf 98930238165) (leaf 48722395174)))) (.fork (.fork (leaf 12355009) (leaf 12371395)) (.fork (leaf 101346452183) (.fork (leaf 12649957) (leaf 12666343)))))) (.fork (.fork (.fork (.fork (leaf 48990863402) (leaf 12961291)) (.fork (leaf 106178880219) (.fork (leaf 106313114331) (leaf 13256239)))) (.fork (.fork (leaf 13272625) (leaf 13551187)) (.fork (leaf 13567573) (.fork (leaf 49393565744) (leaf 113561756385))))) (.fork (.fork (.fork (leaf 113695990497) (leaf 14157469)) (.fork (leaf 14173855) (.fork (leaf 14452417) (leaf 14468803)))) (.fork (.fork (leaf 14747365) (leaf 14763751)) (.fork (leaf 15042313) (.fork (leaf 15058699) (leaf 50064736314)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125777060587) (leaf 125911294699)) (.fork (leaf 15648595) (leaf 15664981))) (.fork (.fork (leaf 15943543) (leaf 15959929)) (.fork (leaf 16238491) (.fork (leaf 16254877) (leaf 50601672770))))) (.fork (.fork (.fork (leaf 135576150771) (leaf 135710384883)) (.fork (leaf 16844773) (.fork (leaf 16861159) (leaf 50870140998)))) (.fork (.fork (leaf 17139721) (leaf 17156107)) (.fork (leaf 140542812919) (.fork (leaf 51004375112) (leaf 142959026937)))))) (.fork (.fork (.fork (.fork (leaf 143093261049) (leaf 17746003)) (.fork (leaf 17762389) (.fork (leaf 18040951) (leaf 18057337)))) (.fork (.fork (leaf 18335899) (leaf 18352285)) (.fork (leaf 18630847) (.fork (leaf 18647233) (leaf 51675545682))))) (.fork (.fork (.fork (leaf 18942181) (leaf 155174331139)) (.fork (leaf 19237129) (.fork (leaf 19532077) (leaf 52078248024)))) (.fork (.fork (leaf 19827025) (leaf 162557207305)) (.fork (leaf 52212482138) (.fork (leaf 164973421323) (leaf 165107655435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52346716252) (leaf 167523869453)) (.fork (leaf 167658103565) (leaf 20744641))) (.fork (.fork (leaf 20761027) (leaf 21039589)) (.fork (leaf 21055975) (.fork (leaf 21334537) (leaf 21350923))))) (.fork (.fork (.fork (leaf 52883652708) (leaf 177322959637)) (.fork (leaf 177457193749) (.fork (leaf 21940819) (leaf 21957205)))) (.fork (.fork (leaf 53152120936) (leaf 22235767)) (.fork (leaf 22252153) (.fork (leaf 182289621785) (leaf 53286355050)))))) (.fork (.fork (.fork (.fork (leaf 184705835803) (leaf 184840069915)) (.fork (leaf 53420589164) (.fork (leaf 187256283933) (leaf 187390518045)))) (.fork (.fork (leaf 53554823278) (leaf 23169769)) (.fork (leaf 189806732063) (.fork (leaf 23464717) (leaf 53823291506))))) (.fork (.fork (.fork (leaf 194773394211) (leaf 24070999)) (.fork (leaf 54091759734) (.fork (leaf 199740056359) (leaf 24677281)))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [256322381096642822933975045,43893531317140859200334999466348551,244597423605445758851319034609527066632,244597423575720689470342858365197520909,29858083935002714665165517558812696,252573765106094788093570493781053444124,2795589178279578608743152335584827031729545696354209435680,43567507215594198805125342282715170,42512821916204311943080085215842339,3763488851832612090560235606057,4536095224758256227553485590570,252573765581478272060221599536183152684,139864739888,145237708850,281815159004971260743622292214492958774,271179793743935201530920368754601496631,24989711405599679413259709092335673,147387617338,42269670743487100654289191162679357,244597423605445758851427121000583958590,139865002050,149533528131,244597423456874818921487508091920977988,3347527697054309484932488564805,146311647304,281811264772426257750606996552715341898,25963385923326578785330459764068428,285803329829589708031888176537700601934,42918648374063510722972253082226768,28337441763843861024850,85176740397914989917835510178734941568115401516723877990109269,212692057483963869696491774885640048734,212692057335377215059369014069516308576,3624840776063483376198047174754,196739374185455023761037313553412001892,34401264525765547754731697400451237,43162096766047774152942870219264184,43242750948432238402841872903016641,285803329997958015855437189731939979542,3208861485626584720714412200215,4199373111202938668743448072472,200934069997743263147610421618313665599715169547812472106789350103350579695409960202146073,9517280827186947756731464952599565459016377273267864676916336515420442,231768110655177176603703527439794577147407836977020789814974716379448545539932527112130845,231768110655177176603676567493127426507613169961933770184301079235026004967451423501881630,231768110655155465145232804511889424552099665793481653105305297410363867140048389466919199,244597423575720690355786573903255998752,244597423575720689470342787995647119649,212692057454219458830693445273608261923,4679294939232693221370652563489260082062472469759923302458068702387476653514758760382657688738321498845384997,2559092895774950292349103764194101960577320,2911758290802637286683556647210,2341300877963929563555027474510490168103211,289791500535351403257753963260164870445,69726928163061935027996488858929300647207106834271264510805079884045486879339359229577761269579419951,271179956122054270383555546618413191472,37321971159045143031472553543995698,2221506200552036980309000792616955120718131,8511587898591835074127705907297906265637644305154609839157732655044198638509996371819879749554485,40891863459700451058728490971697463,212692057335377215059369014069515817272,289791500822561956476607493682885169465,149533593914,311059148824479106845913790120268009787,34887794776707811614253449079099709,41657524977320113908159717963498964063937754140994,42594189297145527381072347183255876,34401314102605517420796239815283015,24015016763624158979734246875468106,2177945404801393765991652593900755492540750,212692057454238801643915383324452229456,33816470357473673844584337948492965503299050341300531329741715276970798536751272333649,44542568424457712653901311507501395,41945152189828673927506035142103380,2733473160643470340087429075285,30830530399281991810323858977591640,4199313873395037688543783948635,33330803134417241576854472471787085776638448631537496449428762174536072465449970209117,4476666848432088471460024291678,25681544371278433360109091213669480081733971702769697084499750811189136842454461747553,380176407275923842260080016913644009504578146004177253,69726928016375449495204260499376912397962189909108852234406504685409294434329169579281593288165364073,2384862337841872064374718752991332957622634,281815158995077412869076046160164295019,434379264366,2515960458219892,326455038325,355448426870,3074590211805559,3237337797071224,26556300031150363001,415049552250,3400085382336891,3558424720544124,3641997804802429,3721181969551742,3804755053810047,473575625088,492905337217,493442273666,4200627558519171,4205026141901188,532101697925,532638634374,4521724145668487,4526122729050504,591164707212,591701643661,610494419342,611031355791,630361067920,649690780050,699087753622,699624690071,42837340469862738669863241236418983,43162591934802553608735312398389673,43486615319706200879726026239840685,33877178760355727878050571133081200469131625555020910689780834414775139295663935099312,33391511537299295610320705656375320742471023845257875809467881312340413224362632974769,33270094731537837813990345386307463915209953694701015197606274331153872887583283253682,33512928343066053947855278124660403778540254549582532637762750882371235923233934315955,33877178760358378148652677232189813573535705831904808797997465709197280476709910909364,33634345148830162014787744493836873710205404977023291357840989157979917441059259847093,45110396607160740651623352146137526,44623698062872319335597100512645559,45110475893359959425771834543509944,45434994447018386152554990564086201,6383830549860794,52284005576271794619,50950777357238407612,3419248493249596529510322622,42302810534544216512,49581595109050618306,49617549139278893507,3329777062053555943322685892,138791064005,138791195078,138791588295,138792243656,138793161161,41944676733798531495709248820711882,41944914447302065171209562179834315,5120248157181329974775091892684,139867361741,139863953870,139866575311,139867099600,42269195287456958222492404841288145,42269433000960491897992718200410578,5159862238438462143571863867859,145238495700,145239019989,145240330710,145236398551,145237971416,145238757849,145238888922,32845135911360809309124606995081206049977846921774461569115809072101346394148668084699,32845135911363459579726713094189819154381927198658359677332440366523487575194643894748,146310074845,146313220574,33087969522889025442989539733434145913308147776655979009272285623318709429799319146975,44218049870799285927118155486925280,2273827090665953,38375192269722751458,38411225464788226531,2577733410642181492685607396,43636038753577603557,3017836126260981110517076456,3020254273048115548219314665,48248287725180031466,48284320920245506539,140938351084,140940448237,42593713841115384949275560861864430,142011306479,142012092912,142014452209,42918232394773811676058716882440690,42918707850803954107855503203832307,143087669748,143085048309,143084655094,143084786167,143085179384,143086752249,143087211002,143087276539,43242988661935772078342186262139388,43243483859711855619406721116672509,144158790142,144159576575]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7752500606423056432338688098669691545460717687968262979338139074261118735045293676698129642812245438851244421337074609830129546309514320406437993804865338415709060417841172734241118012581875613723971428951595965667998312225664121459245122857067311860838682400742648767086048665858336222170449112356323686470063645577449174870259514153544910034138893063581980487617424619639492913747106769982214168761361951011068954001487054502750797380635979828110752191990552044841111782101957506498853211888275762488440176787564257344333025452814667437008979413842638465048083654664013375448235827646219970778964975172621012033136199472255739429827864600099745643060298962196666722609098724188622743690041273618886240608729910196328160271734224528033357288453103124056171244485701954638017930655628182712591950769898822410766219885224699219306376437905074245233692334472647348344182917011761358515628911613431820354027353327822922805308504192997445253328402384023785469104190883047378945344356430806950977979471715661805340416268847575612503015097726410818303490128505785134674061309526763262308271040847714628652713574489386661874212639371331521712946372698025887248822459983819012784631161570752829876992909956468518505417061165406438831977417620898147537379777825191120235674759215050619214710684254077029680868540942091612645717589208032452903217894982114227607432999918979301952831128300624239231707859837917660313240554059659624976228451278419441422307079877048888529780296875354639629721263408852322565516108327463215168587859210492761124461734817512370804299442326432898206767119293881366053002718787462497788798344858747543288444210893641272518108748098042433186798824208083936096012342500235233638001344473024904761385951023291524776088144769731487969582100103398805105835372395522002947342767975295931879539168985116788228149221413228445565807441739242322029670110881611098458471658922852292262552068042727556783916312146705513804674236781686208328596601972280969917930232669617735972316774588897789063902014952948233980644816466662412290895484664728237506631524859532427418055148137249098835531821776700592936455555535606876834379043322798646130656216895801545290697742610498568555443360092547329719318401895235134693455813697844953561641974984526339594428096698072086978659145777475552624271427373036681838384966188126208778328629935565820447443515678672855520015701592860941713634712092425062161236715214272386594074488767623222052028492862634113462831577478189524275137939529920856811967212553362947829664744059229454667073647718538858934054979283717504862371687372810152576018619212125029699190231150213105953517397698177247107299806891115307728704016495558203530131800925723147531917896217905600670054811342224821888039675117564860909862253483059613689693694658857743232004562851005536383904951521677094277615901488542464371147237989158813183336311888173617168304156150486515120531623823201790797333416172664459597132360587368150742593458738660812659351732415404214347010530031124873611304440502978828661019009577582976500202932506588381354587251596801726909606697346111784745737761576178248700685156005445734318008800097846248898393444463356613940247245918566529795294447744853262274613208040146145719893425579168513324006124401401158344643002883866979300032859149254354543980802699129389493871669753763369726890554836083704654426870901770507336061825814631533820937605724684476187771513767445613452007242210789185058996452628081720935360009371844227154214508768420844358656824771793927528045351529570502010508647015608665158393234139224671616485137178325630875076983027909713647116082620759065706200830289104556183239748332975017076760885175753662015827940315177734451539534174297996740515921174656523322696459400566959993345043070715998951553197718744032694159073189367474926426068219310211034573845160047558241720954343722811758617949836432566946401301151843652431664258093054)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [144160100864,144160363009,147384472066,147385389571,147386503684,147384996357,147386044934,147385913863,147384341002,147385455115,147386372620,148457951757,148458738190,148459786767,148459983376,33573636745945457710719405210140025639968749486419013889585238725753435501100621271570,44867086978116139380684467528077843,149531693588,149533921813,149533659671,33816470357476324115186444047601578607703130618184429437958346571392939717797248143896,150606156313,150605697562,150606615067,150605435420,150606221853,34059303969001889978449270686845905366629351196182048769898191828188161572401923396128,34059303969004540249051376785954518471033431473065946878114823122610302753447899206177,126343517323708412793208725492053088176369928314137531294544901272823730722,27853499301476110884,37041964050689364517,37077997245754839590,43243404621879115461828206064210471,42513475589652959781402306807206440,42837994143311386508185462827782697,43162037289307330768059620097659434,42269611266746657269405941041074731,95713178291731974308605838146675282476,43487744333112172858460556668047917,42270799756893072633023721590886958,43811946032154885476094455557788207,44217594224227918884573400583508528,44542112777886345611356556604084785,44866631331544772338139712624661042,45191149885203199064922868645237299,45515668438861625791706024665813556,130278948546192657973803832949946323509,130277650313516863535089566612413616694,132938702611977123426518579699958026807,130279922101853633253984182421229277752,43893095480028267547037878207058489,44542132587345121000604190248211002,45515688248320401180953658309939771,45435014256477161523720047385776700,45110495702818734796936891365200445,44218069680258061298283212308615742,25187042864483209791,26520271082979660352,1782163117026353967805829697,29150615160069886530,29835245866313912899,30483922543940473412,31168553250184499781,34411540808761938502,34447574003827413575,34401264526974030852492955592593992,24528084716521394427198537795204304882777730657691952161473309338787912560474848662089,26286993318058866233089087030530634,231768110655177177597608926210898479125270495975520711347558168139396568890826247380570700,231768110655163607218246031097062678087858527853315086742222187138945718599674897915875918,30830976061325863755319075576123983,29858083932583091976360202806530640,2931520601028285667213412930129,2614616411533125862831633338962,2614616409171798506208734876243,2733434475017242671953838477908,30830500677841897104213320446415445,3763492480381300689683561189974,4952064842608042356492755145304,2931567749578026538715247284825,2931509719957967308410813944410,2753243933792595895187973280347,3684254645279851767947855532636,4714380351965818014969986159197,5051104882929962842485103202910,3565412399737351657696087249503,215350837706835706419815510222974325344,215350837716757361802056456785755214433,3704068939906147500674023887458,4199315081582879438439014732387,4199373110022220940639400628836,4199373111202938668743985861221,4120135278462438794664872514150,3090043417567351111140193866344,2733473164185317266431576445545,3149471793893482829642153792106,2931567749578026538715785073260,2931567748397308810611199840878,4496476307207549781085215986287,244597423456874818921487508091920880240,265862394982951749853871815225852301938,4199373111055364716153771659891,24015403004544226530929624579445364,34401264525766285732600836907078261,10397551318104857167704530050837796929468401166233147544183,4549711394572603867728902718383357571207631481,35374939035030261663501614721929851,354244615838900883189965544579389297277,34401264525766285750615235419705986,69726994941173321810749483453858997670579729424613871122531171462603044068508961511866572077385814662,69726994941173321810749483453858997670579729424613871122531171462603044068508961511866572077385814664,1481023850745019859579198114395175669469838,252563705030931376126233574522846286480,269067353385874082461206165547697994779950149010608683630803997890752288480120728366518930,1211817838318193483097928400268475234515559920094073447495610679468644018901473842506799560159047512920726,244597423605431251298761838672990474904,307072357441409075894304606987517104794,303082807244587407241764982834264806044,303081428020921273522829946884962128541,33270094733350512474506480536800561128970976471605300867682996093899882453835837772447,30830530399283615249872336041448097,305740289611161949215212099532488086179,212692057483963869696599885472127685286,273045939277152375598449223532872389858257873542479106767513844117150792068309764705522343,279013818114069815304313810510634239939463347352047279376799411839868706032460165211919017,212692057483963869696491781488079016619,55660805509654696436816868863805648613869297501200990381335310990289408687,1287211731689061390534399006215223190654449637381280433,334986226650931676194563843172215820979,34401264526975211570229864594412212,3211666673355196804509224523548354820213674678,279013818114063482703456425468047752090042578883867344238370524233549238021778961151201976,5620457541502819598447302273178389679642317499,2068999877609126981555367684919829447742140,2945653665003042088581688901435088437088957,28559851265248772599960081387229887,334986226650931677965469251263178478274,36997412994932088985341109347816132,34401432944849288871359028661457606,356907696754679460478670475375390560967,281815159470450015765102546134716814024,34401264526974473646414915732411081,369546073282943220349425811689477051083,334985658634516796935778865867843703500,303084186616800300898129499820508058317,233962301564917945138891016524679582418,265862476172013705378482625205320028886,751327671079381300143742187551609514912241527158018775,244597423605431250855607527588131934938,34401264547527393225536329593557723,303082807254484882779267842521732223709,180786690887019922300633359198328099551,5268825141150053860269454463713,37484250253795169763518807280128739,212692057454238801643789262742871118568,40891873363221060705815666282468076,5797086282011421563807322980385777983700895193552650077653144172892915,305741587804222453913786439643521487604,341258444614200906683808091031364788934652587824747254,2931567749430452586125570872056,4679294939232693221370652563407748784392385479349928260470453963584568703861481072299959308679093847399502587,45191318289781158529746954191278845,571202995511803371749286424586087752401327734638913177209625290520040359223068115335531446672137475494655,36997412993724048717548217946084097,10544766676478624438165159962418319496776630366195948196610,3049099504547007381474554782094345973371652,334986226591506925170187436274468262661,2931567750906282192812317610758,24015403015424558925480083706876680,334985658654310537019091836544430641930,334985658634503496390561780943600489227,88431287059663199562113333663126607758584455467788,69726928065270778250788766660289183645276108187002333465597294392465284330494484416124141884394607374,22150768283195457215260247317844753,33330803134417241576854472471958728272563123178010383220079220733985632502104261563155,233962301535226727747097546739365712660,245260739499398512666779906751748641558,2814859607507293618933214021940750292456216,271182714529760371142857923549102609178,446096283949101959950209821,353583896776798888393265819896591225631,1030085803425866628615685378850,8511600136226534876773139895227525065687696220760991275123800374022054745841464405870135010038563,273045939277146042997591851655125903163396246709445036802420316727694551366678907750617893,52093929536524157817641,32846217878076470511439017198977959737229877339531364821643605143284433606119894979370,32845135911360809309124606995081206049977846959888745525900678884778518519572294177580,19148843016445345784024781799428911,116933334073062274364467678859900350938675508712240,86177518385,28559851247114885305742838762869556,28559851377683448706722867151115061,2177945404801433382491942245189513439089463,64285172562832214991802025589744495113584210926846770586325816,125910553401,334986226591506924726925142144591860540,271182714529756741413920027870466151251,28272990839433059387277373955401932958065268936801900354681667635624973153,4157629879028874542120529392816713680412252366472342531791720360202864344012591971,289791500535351403848500148974770361189,334986226591504507170451836862151267174,236968727547448260767086522290024252662352056466834517009813836651,289791500574969112473386972039515607916,34239015205649089571513020943799150,289791500535351403996074101564446774128,33270094731537837813998572909143145721688802256349564017411210364266543767750027154290,7258713083013303670230472422430194903333420135508447859573,180791640716103037802978328794078909303,6875365682011389847606433145545590144281239818793201635101816269050746,362234832558000212017263669949102101372,281815158995070158871328370235706610558,285803329829580036330057194135986017152,34059303969002663001014869447098906242610271893555806529126395456768516043953822667652,244597423575720690355480296143245972357,24015403000916416018380011912565642,244597423575720689470036580605187494795,4199335634355046747838459712398,354244615769565360657607717522465985424,24016086405474498940258565040116626,9024291642030057201534229712897559006688680354625874269075,24015403015424706445376282910921620,289786957275600183955413390601866613653,8511587895607895655666271845990288532479368479871256431314329934192480840253882208214351552615319,244597423605445758851427173781705495449,291120891097433160043116065561255809948,291121621264178891503251327662302106525,244597423595539820685468820750049219487,307072357213619646037375237846517355426,212692057483891332376283350875260326820,34401432907372293315395946845311912,24014927625896258540359344638301098,244597423605445758851427173776336655276,24015016763624011405781651561878446,252563705030939839788697532302248219567,305741506674584039602324779197553578929,28292005695212057812208120473619307187848927205271282499128071066152934280230044341170,957909103716947191414602269145377360262650145131467702,212692057474045842272445419133804221367,40891843652658051298895665718629306,180789044280397931634582743388680098748,334985658654325046490110490913550373821,289791906767859638938543304787067802559,334986226591504509679515244874985903041,37321971167507476194809173950993347,271182714549567412066571908728794911685,34059303969001889978449270687017547862554025742654935540548650387637721609056214750151,303082807254493345260005092149665469384,11280538133259982205459231384879482356524236259778277807049,69726994941173321810749483453858997670579729424613871122531171462603044068508961511866572077385814986,34401432944848993723449451261203403,265862476172014913714006429475520648141,456864139551038102804587079483577303189615812918262209269525451922007595062225,233962301564917944991317048532981879764,2703702151933648721566110946261,395349592143699062636748570837797698532791634692368678562785855221509754622936,3149775534306950857793158884624749757495010023001837770074838492079364709713089498,212692057483891332376283350872844178396,281815159173344404860799690075618579421,312388539099347892855931011531362997214,24015492194255199235868844431807455,16552328118235511658635480247243746,334985658654325046490164494525854913507,334986226591490000208712833665045631972,334985658654323837564344945868183180261,38332820853852479156581984059064811891853054785529990036307918568115988413711874232071990527841310244004857025510,1039012193923822782862249918272747284143599717454744163665593979271057354717210546356211848167,41378651200961074599653096927499240,307070978079091239923713595659675702249,2901971892952276043554826052449351789286378,271179793743935201530920368754333062123,40891873363221060489669272447751149,69726928114169588147544625748704044848402181738301980133293906853666938894556728655572923880092111854,24014927624687332720740317417149424,51227256317476711836959555560443709484237888551606605877515256,1292718105957188342760727549113393992771404890359721131058524825128172985124145399906497844354027258288522633397164031893179956819425700795651071]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1363779637436566365797787050787205014161770039750033668973370714015121814379319257510746455032839127746214198274022333380794888127221034502980102410941448277759134287084227212343134788202399805075353629709970641714578994201492589697311209252356670827827591266420504466794758666972867330253446211228917462753413859641456084353038229651931960555157759698508484838890471430271516132236288993369923350179533630643022940600993600331271386286468247699541249134033404158174946723962961308987667642787032638703122069697359252964869494011621177097567230922999177512998683782510863361635837756078019523773782698404239065946425717833501508654482347816063252961803084465259628717457097132718432750934785919965780317048436954294234947080160061620638126509660584052393762116991218709907269736046310637574681620409524681179217482317452967449282271905526823913512104909394352107655263124333045543047487511644279710984995329536225071251622294295812831577589753286090951098982006685371780286730406066292212774336219503490530462813656027247568127502550805725724914911842660161898137622546494844600892374232334228494627521232018699291121848692892304792795447073920161410382844611628415885930938236465532983081906140869188968954831409759749291871143154814158349104114787276998297032158728253565003105552823078219190096803554959230215177756722361855644160497983564008905683452294557720583626726855502184794483694132754615376327739475381285953250802635695015467933100837339961061337200006889516782086351653726391586765142323006287389076760280627434238400930703340469314158807693433789799219958652920215822363683474042237874832581728558955381573622409958255733794731894802017192094183443797988741209257934720311257471931129997134455950795112686522576424927073884458117537238007047463247101738635111573593964138936186871161326838966462974015944674339821519637507706204223517958598695090866530786154544330448923061336563198603747554856686367414724535183361184676656151355933554456135430528522798922228173276948589647448327038619101638003394844303199724705902048331559435370336298936285940867673114115303320638311743255028187773168834589407795935634618895957957615265592070029785878024452059342160645269604121130944084416308864007128678708422409045796851381460571312295046015380356824447694500171838285837258540831330237963039777745769763666559311073992897324902969582353927000372127877678743926520960137371011443331329948992552828841289650775978658182101786714583944766921035716952337166138448388993514583209436151847946374441408378886046625936826453638699908778829818625773338195245795949420146630340518890876840356121764064660097565991512949096799295048144992446151123068231442892662977171969418077699812393588916970099597194798940414989776656150293618001597276438762831858418532645138507612998187717434696353893015189942479142350777998737397180639166860427889202190904726800066508710919383088565893380211839322727301739890089463817175994548093921451403045697997312494911424105662897329725758140751929946977251297421651396607048490017871226811777045076816688578547148622852086992775513841490397665627396476468093921542395990370834337497415934046976861372113218712362484364641185846320385443769957825413649607692241142788854164191125779436676695247297780707223636607282650395078054115218921345350068561330656412758345438379135238593238510762638108574971777773730069645584957865043793698630370285088234087894831285592219250267096088928376555596813276298846887379203111237746632990644487999983692272415605240093260696281640821454373996916641486510590368740502186043099608087289110656328833503113744320132700694936513074286078650260239257054572839146604576087790844106366422515367365161841498353888412764914140854878577025607464508100120713685056005879626117067848666520121476962713806853140039422567672828426446927319243479227498750181650856225999393389494791049377747124868988258238972465836013225228320117022942657690516388021995324695669612973381772432860700545712664425847293051491356718968043399599082481936813044962038364558459521932058930473591639708191170322161563394423930537847140843498795684568959513907843040146)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [212692057335377215059369014069516080339,4199373110760162767775937893589,29858083932583091976322824780813528,1595459957349382108992000183049648198050710214917854425,281815159173343196230200044816904393947,272548616040757967372168466194826401572613410851500174479957597560193703234111720293569757,30830530399281401352353118770599135,25963385919704523783019442320741602,34401432907372293261343950929171683,372204529363633854591404245344308794596,354244615838900884223001227105633670373,2341300879343272075559443289259857728181478,5620277838513471104152997434859958932336874727,1287211732179710479923571814735222447685150040179250408,334986226650931677965757481639330190569,334985658634503496242735626774791329002,28292005695210401271758548717903158946271792950844126799587669328484584789996691952875,2814891514334511264904423498508034680886517,4098382324281635187716265585656323970924964850833330100538599848645484925335016700,3049095516132774056459739129932759820211453,303084186616802718602122595749840819454,303084186587093367470663023254363706624,269067353385867749860348780505111408850814765125541813557921983749401248825048337539831041,2253088622369152620088063758175153749060482582861300474485348913658035681126347864430773441796,4640294272155848627069381402042089898038306710010700674148095244982071858118324568346886090444060024102644786556416660741,54455112777958980424966,27422946905149826026989546490664200,28292005695212057812208120875353818252596496090761805584418721696703682725928253166857,26286983396404664655827450216944906,26286993318060046896774012997833995,203386325559850936588295129537867519244,36835133924361464179372770690438413,36672854840491326993900825301062926,4199373111055454801342875604239,29858083936209869489209903001539858,29858083932583092084409215837705491,25963385923326578659207678086092052,29858083932583092084461992395838741,5308427139790646515001352918294,5437272044353652465894066197783,5546266388730122256313482351896,5506652307472990087516710376729,5229169955971864506967905408282,5189555874714732338171133433115,5397655544949697129464526443804,5348137943378281918468561474845,5556111869978225804651614344478,5516497788721093635854842369311,5159874335076400882013458011426,5358043881839388128300522247459,5556114288125048972284382123300,5476883707463961467058070394150,5397713584015876623325587445031,5278658539781617894542712935720,24015403015424558907461287150884138,22068687852418981315028874801878315,40891873363220764783220973956240685,34401432944849288853340232105465134,37484250253795169691344663130608944,16227868971188613699526193811035441,15903191961205158444067850701903154,15903033485536726505748238111872307,15903310803448929840574241018221876,35374988619123491063346348387079477,265862476172011286936547585587996529974,41657524977319446616675792362226858838780171883831,8511587898592624298191988117711081987948743675171183284374669725155947162362567705399016734233912,1269232338635846822229556890971410757991748189237450042,147926982216576352917227587923397855774179279168425637275484991414711485003704822113228973554437363003,48260448259728889482024971660455322694906999616488513717895159594884699453,46935312961145101234837498534898133808036386693831799499303954943915234622,330041766593454182076880191,41945072953197184699051416328705344,42269591506855611425834572349281601,45110396607160740651623356712457538,43161958108293513674419926818985283,43242849976383154589251181092115780,14274088631965609663631308454577677358383535429,6669938462343471475432667843990904493600036108279608350022,18457473108456599583854524735637139835621555444740368742284685687190778393593976250189838885066057,43893095500583696027472894103885131,114098214224,24989711405600417246976269611570515,388070205934956382462776665,147926982216576352917279464589511004788321757361554628829956592972440501609571939999368628734149432669,45110475893359664259779680321901918,2510092900282757299046933153283075968046436,5279133646005376947520297604456,34401264581377316174745946485429609,3495972896744041673226151105898,43893184654028370315877685861258603,9927283403334390638094779486510546349790977383363429483879336426549256192394260843790903834726533769089946988,1481023850745346749501718801246537436632432,303082807244580152652856726250561213817,4679299420636222197717160483660537106599574169529752226771044166456723087654088724011571209604155826130490746,289786876145961771415217476801295684988,4679299420636222197719149412392820572135651767493687800185373720877518130298319182749520812800983256803677565,50910718856896465976399917911569700475959385086811052489456986673391244673,127616273219113694139964103746319029635,269067353385884937969572163941018782917298788827483347160292087251302051170498505707263364,571203542558132592493738346130258603530322817411971205310149595407943903985421318663690653091174904075654,291121134763639718960558638954847081866,4679299420636222197719149169522147432627861036190493333542643819057114469927620975868402549386705373753349515,2204199758937124947684468037585783218400268341917949545526660818656655456700843717498798249356,4679299420636222197717160483727241492735983981928642218396990996136048177779121545950876142363512360465962381,4679299420636222197723129091153921841624509001789921643784458774079492343163939536285551132934846996489016718,4679299420636222197723128726747871838629639557198032651574950698430171308045740302304793734827072767020602767,4679299420636222197717160119410119814275373372130644697361249171005440765377928489296744383559602350153897360,4679299420636222197717160119447181425567030238501100516824971896274328739428557326841948174812933123301545361,566442171894024490608754945233536005343487229376183378639808397763771062478119712458427133244725177662601630754903442,4640294272155848627069381402090981745409752834800996302963409201772347702303211822448458104012426534253946942705071396243,4679299420636222197722133716106160746579914277424327512879107609849240212990728177916858308086650574815204756,4679299420636222230318687923349216420012288349959552656423405557710599004908499079402104380276138140753827221,571203542558132592493738346130258603530322816608306023751423623863092989395364777827085957592138985346454,4640294272155848627069381402090978761470334376081143370669920320847307099566307038362153461228565175296964867504818197911,4640294272155848627069381402090981745774003252093320503760808309301757497298663104770734264247141361079991496181047989656,571203542558132597469217247222474634508333118572258701904880004557175512216941330213075961023141207184793,571203542558132597469581497639766958709130517679788111699875455839497788377176045039902005576617183778202,4679299420636222197713181290685229992921996449212731483461438345247546297318335408145684635422554973246952859,4679299420636222205874255600169828790691819141302061469509923779832022340516349268962431981398227665744401820,4679299420636222205874255843040501930199609872605255936152653681652426000887047475843550244812505548794729885,4640294272155848627069381402062463242105320446885562264123077015047036939787339997261828297956180022883304782294480426398,4599946617810740680354914039637524675546024139876992802586188193199328034027121867637221543034839255749566975911481415071,4599946617810740680354914039645675306431861254833737972860864437689449509592358202394356472118439900946007729007843448224,492563410275784842085731692074873019364471371710494295564350780700362016695746261068288353046045409167193952596628897,22478475410929869877562195434022671743788319799797201561637223685940140309664971503363289616698626021595219179222232945759650,4640294272155848627069107995750383869586998703725200968421305086064070674906985952046829820317837128111292351597233935779,4640294272155848627069381402090981248086516425014354147581161054951507601847061025100740663548449641094449930171695863204,4660468099328402600426615083311598675362565127186793711302592755401920377050696655496157642865216256566883318556923106725,311421651565644003200113407811070508952850728869597557575209863970782907583349740169030610841689771085296793895849517903891240358,4640294272155848627069381402090981745713294849211266470294575124541883030889108338914220037167187594710351955583821780391,2595530238574312794398315562486148939275439415652855027713988935271059787694013433827645569582181458594690582270600899672220461274536,4599946617810740680354914039649743409959250979241946288642207880655051243698336262545878222365769878018645631676964771242,37682762693105587653456253808123625949486841844506091463078862618948828381682794026722550863412408424291031269053357426316715,37682762693105587653467455812810746908223394856045190329990482973489581098445809519634401091909432098433945147951402553808300,102285481389,34401264526974473574346326309705135,180786691213895330036846605238414874033,1481004571746467187767210688394810408146355,13202983128245516506623520665225158532456879541,2902234423838251931440130062349815307670969,343610791852814515578132974900399412666,45367538330292227616272268716490935476867463367153905330624921753973891459610910508354908791749643674571184992847907713553851,5538029581334500441439485526808453161907907325244209552513777727245955201483641990218160612023316151572638839569763112380,2902234423838578786295684908552753237824959,3416560507910239611035742369833578964194947728648158484101334373215231937342772672,350924061353539424318362089001740211650,24015403004543193477223899436586436,877108569188086326858592593098039994441630826592665193215326000582,371650874001753928632502398449103950387969587323752292780545879666214299806324153264876975736150960398677106854118784480636409287,528259996122553125859839694090074859684572028957901408817184347603,271179956122074826550266030353585804756,271179956122054274811332581657615799765,960911027232220818239393647272359377425656651473589721,5120677323338031513768032310750,45367538330292227616272265435781767113772672307656936656037553544017336231682526025401417685523024087642265715613253127738849,37682762693105587653467455812777351736945558193947169467103852182270278828890798451371825359881030604466051810689715372398050,244597423605431251003613896115611932131,4565831178013690097371721864679,4599946617810740680354914039645672322128125674435424429957577559022693807145634815292048664368279887789123310202839471593,2528847396715896619477678859409589013990217298250248603016127105193835419870345546226619762180320409289477322619310896462848749311467,417060608875695849278668127531578986299055294460341430691959047073727948002806,1878361041575824711347503666650332554254161421114188618757101102324865104325867285907916297727]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3954466436781036818527481718316806980358833521870437605897545620678778133890034968404946049855879089115747465046263038108760447666447425124381992498410230164243278008274931291053697491919702282934800272805250034537527202514424093866444906306980521723565713889693931382783009195123166275137486830933138625061137657516969074023382754437605844948768759552018923436540508227817744102185711097125284178981014097151295201132046338973051672242965680625845825537553964858615253818717021040510997887312631058853421959169998714635872845329483534797549143263493596598684568861591418671262037043545296987133039200254386223620477637510244082584220344791997090610122747876726122051888637419903336056227355513203947132439229073489755214293092051307138044536654171423508394492191411365296532937158558083973567480675015893832688262245495685224041327550858932734956767918330467244761840910171285601256749253557783862637010607173605740180487927790500267158965388729404797549515116059752395278553986735712949930172500587858072527749931811274000289461407966321642549113738241375884389124693690809689336392377042207072454163623648315427634864248992571989461540538470672666357187650687174662471817902942192782635845577849879277694202502723996681548595722885839713547952088786860015353781747485341139959467848556813057468612098178428219085360948824693114179207079837407035970401628563532228725466156068937754103239214210076509979872373965687217116891534478185157185230560040715991282618765423110636439787757211316711947984614157528738549895375650018693298055491611224835838391920078164086340507678092738436839342611329212437929338885446732931941380401211262996747154257267954412264191115278704682799913953601678510353107619142386050794463385826005354854147633164801297033398717758858220772291098354032763446007429962964610687997647236301370941143076150947109159595654216464265329363172485447032946179842829569959149651665841939230290391156824568015669194336864876696782362674238164146001238339324799272590031544702345303888856371051706685077476487898722063800571223344863724812592370392684510757012518357096597234292200773597996849986161639809023911390128434911432710338770879140923305177404062564913792935700190395251859448572171658935239616406065186939825508995156067065624777514296630683271149688020391403422909637696567404906753063575778664628023371185347608763572528376658277798931915669392046443844431701501679681825084259528472369597458160510002503407518339981668007716102286490687901250426150357095425399000919709860390363369655704895418253122271002897700146140724042499457040534452105176058949392253999825809851362947761508281623605350977890551315039797284492702801698054607011958270326666863601531797377750039535816899961575563030731911041799747158030709934470593834827723532809126084648949812281353202454908890279549394737083265309805187837684330555451226029006509855510725549525236076159715589928534107128038142968221529794182778277513479099277035403053223055430164055731191678541837883977958584483701880628277852790929250525031849890827483064301792398435825430132041732960781644023563830202556485254187916879702731238709260843329890939420920095794769931869694445430712154394099740727388796607810043480244239802620547423201955716092475774549955811995774514610974997910006186527400132574281209574846411814179363072141009842750220798885158514066144405635806687741666617060876344839455629673342747337675521808183620792781070042760870822410721836585296487621496892277409043068662566049662066771338498714310280815739920304167397403062440045387200060772755578059111153785832087732372701)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [334986145461866095072833575474259826420,212692057454238801643807279340403562352,334986145461851585602031137876040488818,334986145461851585159093107324897466227,1508689152070141671132131361282143134982621822998943653,204326359652677446275835083036899110989939148536059278202539718704425159222895254164436011411237374512969182928176358510611118715389081655222,4599946617810740680354914039637521193736926940141028531738744354053690902101035147898930582460214994468439158901669205943,8458994099313941867413203142955824412973214897940089439492934469969032653945730440439234038205545548875929595,3179077174009660196687355942908,5538029581334500441439485927342693521168906233413192375435213439674198995321936767496393183305741282845947824486205200382,37682762693105587653467455812810722460309869745012419144371374615304673023973141527473214079827222888812650592262321663481855]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1905337122330047072225746848727114773218328389560737860159331564200227001070206895413070185231887017417307992343548836293305654647375462603696767826975194752699501123757631923653553323968149223147568873683759780721795782989562088286076695886674827678534870566459564717114280418240913013308758665278319501279205507309024652252110957063025697187247619072950056428032518300738910671381983915802818443293557261751138861401531514564180085237215769674545080671805760535499351881704371848369885936386249504771323193933853596877456507627870905178809119049582565018501503921360375945150115411149710037248667343529688717217128971436495765886502213682949971458310167249293301870165141919195627829959238607234273775240811927917461447897803473443557180232969368820729420251401459759777685595060712290711919843446754098186687511507370176450165317574773104804876126241256864430393421123484356196873615274845514971953904327872118906541993371458988500193688578022429244454227717664129678192951124062985931182452793817786711469152738588218543006291166066379132378541602122350057135657795135635347009947866224849940163487152320295487795112373932866949900839820231083995667238668885314120307328146202106146134534552507492818930583832694448386655736711858168943053260004877276500730924357607071890300826977812547975392479429425055974267379288995304641891007609544595899946613257284190459905228086100036849716168327570856143136546678468853851918960974071753174361911239955935461045158970417980568460994857092897824164234410478597806381426145079527489258464423449392418179271984551407483551906435969850280223870119350058652833437107029566072520190941880290601444035367077264942337247230607900323300494550869723853143196472554666163385616428317646792405493031246866066398293277049334992834986283705716127749562409802251325906540641973853803055002493475620142082555032391600358004593898894179956678623948180270292029084244209279480640788125906339681801670382631635909187679012343734301252541051291713717563818519836478318110722372276931905972987918597980858628009087821669657137853001621785386096341953189399173870115052715972077092778620421045147439446762086771691863759384690266459898722818431152705013521821786871551610539536247137408340729513299957436021218294781244719568559345068430017516272466719105995296463417004428745175059998426575492219509322224249488400381482278711083763215514841165838125292342029449819905746192179341674979191246663155328883056096855274149198016437802949942244550719281359141348380076004398665687881548105892198947904889274858356127332931000799368751462075982489591489027735894307615797753719085081673976933584231993780793592469752867491087365223094743009909355360726875110599595399185324218220393775557150054566394485421340907742429669222937456496572400094516251155360196089363271148909100421248847744)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [43244315818292581986897891318306816,37682762693105587653467455812810722460309869745012419144371374615304623984115833819029746612722354078918774792610411788212225,315971628572131556474181719606844038374655247240072655257643096081,32845135913176134240242848244682916368142949975562645347409162129269497141447198414869,2572472061417513197083711146365639723119650805679489345969666500810850275421285044253972415793546526632876637230660163606,21073691127132268275648382390164365251912918374969455351181234809643098185919176028912327334879532529681071958806467281262615,21073691127132268275648382390564887265579805029251557142436286743669037901481772414512405270031590980840539221976246873331736,21073691127132268275648382390564862821148089015418521921088025831131105283861048423277397636346198728264942061935772672563225,21073691127132268275648382390331263686509894907448321496256285470015292134951750422583533898818819559692238643892685648271387,21073691127132268257300393462644315178163793467342514679772971559937818152686079358187847153168816262105145264233108511758364,21073691127132268275648382390564883191507852360279384605544909924912715798544985082639903997750692272077939695302834506536989,2539938075492379878915992589538121435021096153907736224269208600630601860462938637995573796704728827270692912566516863214876601980958,20534608192822723384120119725003574735962516727983950025127427679777009214701644674031611598217794238765143256961816840807881841395734563,45367538330292227652997367903089853265060970984726692832563656765725402948476767485738429726984081587234179860536958841362477,2373971310124390039708249346681830655825967,21073691127132268110509761437787878451003524468408216887348639750303352028746601084585733705606426097567125473899711024961584,10147459270469437503209418292459546696107447622323584471758144955130400788498755385365625615825105834999191601,21073691127132268275648382390164365254399534557018388561958146048971131597694840291799849091283335136939941824309190428039219,2373971310124390039708249346692825772103736,21073691127132268275648382390164340805491362965753541792067254709521726073238836601492431214062015528975452138230041486137403,2107401603209532760821308891497283840891570762531036050143925096096367899396417603366788692496271095545910916412776259656122399561788,21073691127132268275648382390130966008055098745716119577908355457731058815077013901962008688939793345760129629635932703529024,4599946617810740680353546607436965560599414467131832227059572827477081733925810598590196415280164168767952138337075173441,1643333277851200350167818181110087466559919368892454981,19960139378827648578792758921861190,19311052775673282159532403795105865,281815159173344406336611280158658566222,18824324472458768444223765541558357,34401264525765547826800286557706326,153389468663314267560449581984704047137855101344084154974120338226444214184993958331303469015513864282,33330803134418014599420071232040086652619369328911254208656965803116426937001869482077,8511596062154946510101255083448927863234286531408730097686290423925494598457813025408136489736290,303081509101040876746742897576557942884,18057492946359417850984753244595070595819159781877648494342451914422719492601600292621421934712934,5618724890024716334866233000933547283466444553284495435265229700031879693148884838511407316815497467460948550889188202601,37682762693105587653456254081363064037201887038057241775165787355906750055057559748219912852696517726072320252982490757699692,4599946617810740680354914039649746394080794646607961321334396315320276815279112466059587392832583703450750157660268632175,307070978049389141609337979003818416240,289791500822561956476607513468725762161,4599946617810740680354914039637524178222787730090350755053600144476324200355051888427364376824871196441206853904787150962,45367538330292227616272265435681634568843943765106481052312729451442126220487712755461577349910306090157054981853476340996214,3111244093995536193421037920006558460694077258019810261642213943714239638014768429153569023685142238932141974189961463071833537484919,89161413381229870248192686123753782104982552189049,47371563053654512605308,8564183123648343100576448003193635885614733440,84176445466034819109764858844772842501464254091182361590609225497654549453965836423944361414533913713680305985666,1414231471828726094334125533713956504931691933099491785594970271934706608551772406506468293660577371321796833009103785260078212421765,311059554472671179879322269065293731974,2341300877963998888197227455792690379528327,2941454345225658593522458630281,4061290860783427467529122669567147210045157850287957508591033783327357646390335633,135575279770,334986226650931677965469249056102160539,312389269266093624316066273632409295004,291120890938976835014587295810262341790,1335374072544074467467974989796587509091684458524487939382039145947532121767334644964877727855596553923571020654572865581433635101473816749119664,3044700021336636636791155979587124452078629669685835761811214400377996209274772080755895612870966018085120850439781011902428614858931,1104537906381506617713100182263364248012994331827312829,18418567331989838239479334831397056,1731607412427709462916500852081424831338017510534919794917630660496181237071485588472665118919,124955209241135112543607053032174969388263898742472393300585320343114825195402071329397797714214164681,279013818114063482703456425468047874692681195849932235373673872820329101201559336915474634,34401264525765105032823350836500683,27745630069268270497961019489669468920041528969262595325829801496536722645484995778766,2351396536292164468463608112800688386764258933008477359089769700318529462408743147609641037611951983180471255792535853414092000827602,388071239078751689385285844,4199393665450719392253900003542,312388539099347892856147217306880284887,354249403002612062446896464730129766617,44866799730080611750315052947904733,1039012193923822782862249918272747284143599717454744207227718471132212799457227429393804466399,1306811905006323076987107808373175211170016,2703769857682865580741826779362,426754503997075399563647203,4599946617810740680354914039645672322128125674435424537807237657120530073929715633429908938622288721640260200729520740581,3111309755362804191233874615850274739775921333800159737767163049309776654193200349486927148079036794971955315729869484591967182624999,16713943590071195630857140886214889,45110396656728470197317215730112773,552514816676287322310940934,446118420186129790085994759,25963385919706884966285067473131784,2009142084206316353665429595411869469874442,36997581370494353021875997641021708,5358054767337447548324912797965,561516921119475180707386967730184245317659287656994911437058088122891094849313863938748775063245799700430171475646734,40891804031323239267053499924093199,2253109510309643503888491789018205546340521904875533293732599745584020376933767619398756473104,141578684861917544822378289598755248403,35537188440981190927180290747734293,1219691643706588112381437673259745670076694,172635677713470004940854173751437138095495677405307103453121463558254347770046374704300696452056907246104642991786058329232611609,147926982216576352917472148958602742827766894052586112826147221532002381714111938509994470273388550429,371650874001753928632594196633122323434594523983416205033108425623145402561349236374107133554224667570874278919939202946200344863,9024291642030057201534229712897559006688662335829318277409,3016268536164266604342101360234427708220789828257075796258,777481973821236555176952974677907666449229027459229721282288289527613871142152774962509242394508570648687719570402708087541849881920800708204835,5738351814048855271098763283863948781510223906521364044068,149841293847925596900229548281611552920988482424292521829582025377202587021849073735885459402337458470,314022167692855073746685016473458323863754056438121008105440744964518805796404339459186972553634347762762642905012519,82523071483273527689126907517044099398267518062003309953645172941872608149108878182839212803744384549518245108008,45168465896366716905254201034155215292208902796956180541182348742622615849,2060145019191591904061881325866,16458891953820091007365321505732923084446472491,2009142086154061569830041111404025210837292,37765394689204368728325238026273064621434351444283149960772272531339430069334895475479028173770563620973713867437202238183725,233260080364383015157669552577570554881541369200195161351787164406670817576131465435322671,35121170814043374332528783994183767277032232047502945679153072189412000699545461799124933306291586796008579391591788455237936,18323802804704559286357293942616511972330123725821967129970609977960724586720824906672006751492401,37765394689204368728325242674247612532827640792285430347931574241476907499697790667211945675698684910926094880305566693038386,528259996122553125861043972448402215669221564191593622248404130099,314022468434755030308014507159774396235696399938528206236312459135724093704307841026031758602577355501341361706211648,2351396536292164468463608112800688386730863765212449794191484801702746117439067141361003032047258881281691504710041834121468697483586,2572472061417513197083711146361562666984663057968342299108145188692127015777709788979079349038006251228931741285856942404,285804709508811731431063030512051755333,37078542593447568322761323724806475,282480259840127418054408643319870986575,2297891165050778758643886168400,1861977714913116582387790874126180550281165521479731682005397565646424365744329823467641149780,370205900027974678770231356408006351189,30830500677841897104213321788594518,141578684743054746360569282718940666199,36997412993723163165631924589042008,172635677713467541714258339175258939875060498119564926206855652153057832570515311418161653072022222471147984598954402784426957145,21073691127132268257300393462410691596109943927080559180660676797403147345553320461474889477313260979597887704074347033499994,4599946617810740680354914039637524675546024139876992802586188193199328034027121867637221543034839255749566975911481416027,2572472061417513208283254842652871853962824908295539561072348047765154280435627648333885477631946787753815447500142778717,21073691127132268202256422303746962985103069106161290928982350629509694710164482423119367344433378726555569508318300260637023,21073691127132268275648382390531512473614096409721787991986592221493399884424967373752807636754472543449971180520005221587298,8511587895607895655666271845990288532479343953954830190541925356514564543382586595671148938565987,15578673360393458889242213577300325,131005367631668677166586640591599544643296258502258202356010406212806402018932850953065569745963923633465812714777334715036447132441230023014,224648781046993419442196457792586488167,44866631352100200764527135483402600,94907467507473810757930098998893294592555511523200943161735537709804724540278556422012070459107559496019223935572457345142798526851108149610,172635677713470004940909217718220666167817446977615995285085916434539999093575652377313177980979326984962929393914203004685359468,1039013688504215683199846178616641243370080105073363187318287472099780657836957790580113840493,372204042496676520563914927684375877998,26309973458911816350915357375796114938979361593713,311059148824475478297567515156626938226,37682762693105587653467455812810746908223394900517495332835585851054164282082445579127257763111175386685462876222210437126515,11196291815866810011968004041531986138970036596,237084371887750154247061116714514507442922106971863562658211980644824010896799375208970599249223844876749929821154422203498659846057153007118852542714851544703066936103454237628796,30830500677841897104197928625805703,212692057454238801643879352328409586056,233962301535226727747097546726480320905,55661560480308426244298782037896671240598991612808452383251991116187965834,37682762693105587653467455812810698013391537549130451595750617985650356102631865386654156561152695168149148352613302910687628,172635677713467541714111548543507723398436212055665068931363203275830348912057355290024045225795045720778857750802369724534593937,25963385885849878413301353515620756,2373975297808347677849115158994580443404694,281816538674303064078691374547804264855,371650874001753928632502425326040856521616134880792755370253672871876430761283075922362885036499650496721065909605773258952645017,3763492480381030438511077398940,233962301564917944548541147577282632093,212692057483930019773542571871187147167,3050580465614672569824460446115,1017796326450663813898155357799849828476367701811501478,312389269266093624316282446414523079080,8624598586899451919781007576832566687012018743184959159216480508757983516904014695068902675363420253862664617,334985658654310536871517881755730975146,212692057929625917110103585463821408685,34400779250852296318503275804760494,43811946052710313902492873532807599,112543654968936352920353586962009383450412436822449,371650874001753928632502425326040856521620114013059659601877217125960266622118572064746187301653414560608451424648703739921799602,265862475864987647722754664827483330996,289786876136058250362902517877879478709,289791906777793382988576456890967005622,289791501060241607873256039778228804024,289791906708468739755433353964437281211,40891804034950016671849786357062077,289791500535351403258168309819045747135,265862394982954168886102676221156923840,334985658624599976076242709947388533185,332934946894930164532674389519950816254400453669990413931778572437278433581511,21624866279943220386764666294033312586393654251881736308310862053958150025757281930016762929033470204037885588345291913957059146018822601,34401432941222658986463332766325194,22068687892321207279888501615794636,334985658634516796935760783291291802061,271466519819654172964233527870139806806520137470813457688081331401718656087903779291608058333664936721652135555122862948473739726,22581427135289880746448,362783067045703882673869228308756529454725358463187407900583364557380045412818,2814902813746090523622507485805807757531606,488765274418021663360330470658636408549868359945721785088722704864,18032255957216191292787578984677162781435333805673644965421955954763004558370756729335,2941483367563356061683125033467,10883961594388411895522869798125557638058613247]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4654385660576749460997501515767037646768550039909310922534489666988576151715180575611954747549774396376082660407938489717318192383482284961401299684225327379219395305793468637244832530778251559527842247792545778286048334642115038769565607766995099544813749582713140766585148140437286495068568360705690829848339356897338508117116189999885883075224800866600974225749721376030773619427378544789405538094582227638081914325852086825153733471715479652727440901228889196164333871968249658547348493502940491674314826527612142132098576910544228015364406926399537507662007303264021202326165322974993434269159977599921133818475584432872070205341538259519293642076059541297265323540657970660865973318015822547712348701764199932783599089982803575953294685619906738142259340580803300804215006139689305229082982168814161351325551815522387741786835386244604672317602186884264685052155663661052420397630824932112083379340483317483291109919662659591616323510409018412844667796313725783770043301475876777690251059554434908677974735788003088184250499354443508423648289095921349524975259930346768442317630555491150928483745509480093593387376976745237234439299307712199609451388293363082418882064842507702040619106850834001825702422683472723442962899567131818579680802015288167746009758115725409530213190236861878971089764661227735198616165470530819545575523664044653149499257573872575609371183653270260750578284034925076822363094524370178301718797140565496065334803828263501696203813746372039285934375154273409918977767070234053558848743882709802368621288067343573296033985556665093508717233091461201133666449194676657002839728819487074596109439236545211738090486085479139893726252500205798266442286201247167843143864739641940529376826285342852255791576518337766444832154859431873029744487155152620730186326067093233761245105267165245602446045750027724563221934104119846564063293395640979052589364014721839627721157660656627414479959070756032344522854257581961004519424018143850621558061578608591141875877889773619784459291396540309894528389021380468916379333820320095852355656970554361553100471832184568630528120843306250353920244500034336568147067475681947042000988036650076699452049751084740329848046026409674750791370298186691527615992640775803278210851953318509963252335780095413486246044201745138552503871719725156474278211144011387361949656665694937732015961423959258897439907325676812777729935272876285838563690488738213623556075020208057751345933181231599144690158433335438193070328270687382257850612783034366195479999290050362462295576499223301253646437908823634310021251525334530487288330402817499875743342283123410850432706698201981217065120522915223130873460331231540803568332776887653804321594417212217652345816212558674004699768302719593281696603043624439064630252960666316732130573545289714661464021574844174883240268291908420191700750556232600199149541324587389061101267422457240953978339812086919748397002862823495831366227080655454204279138235884003624871900728690534530675928757710667174862477346254027357944124528560940912405326997795993227445955360227098705991581602678339020550200016504919703063380036857305632953039728907018303686169633883438291967804068714671044327882416250425720443366245609278949575264531438693069256322697338076116069754702967997335151734563237588056678630728088324551044508060912123063841812273131127746574046096295924287081501205992419338177297989360848199079106010369379919169103909391919408225215207954129168561188171800232923004414600700872514462906867806780111362078887932264999910488923900907476406557682263380211455422141220817747299898825967120503423327033479004437117105854510825282272253752575626910186415645458257802778397042615438406948163937214015523315811226024467265316890312840656427773951636125102563930474440560496418033670790803543641788929011631576551279358)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1328608593064991692509823165238138918017538,30830530399281401442425111318010386,2971918885238406206864336914482722383666307056549864305856032378553941477528345439,41945241321511058780127383565474656,21073691127132268110509759797149557553163053614329540512492609527931195998292352849745785617443729077858036437003785306479459,252563705030939839641123597313348868964,11413890181929088823390202195456642999902275305499021629760498182972557280997624951622517794509687240271008634758495437538954210565823708006247930747,30830530399283615249898735058951126,5449923915134968044179806128319486346648121632151304605149217912693389840517638372251369696525060648116263905,45698066314687351915748223089798152633686874649139077265679877941654539127300681698314012290742881730066061321625764806892514,1731607412427531598124033889276242097356585122174911668885117074142467936610679990329486613477,28292005695212057812213056987291270805975392112818954550643019273749835019820090170342,180786690887019920381739585985157635047,37484250245332836636206585845586921,5516518345920857878089835912173,84776730046938696971980846140639459486599932550130,271180036964453118732646767208907840500,289791906470745565996116862691509181431,172635677713467540361295905217046902946632920986681711175633240831553689623823607087466191116763811924264719356598066041126493176,172635677713467540361295905217046902946632920986681711175633240831554694009197996946737980149534563062805809983913265948577078265,172635677713467540361295905217046902946632920986681711175633240831554694009197996946737980144217407651133194342351883096312355834,21073691127132268110509754054815295769852651487632044821244292093695518752908155162044218764739711734480681938046060666657787,14538188717383966537077115893815628735301766030635084102229988661838015100179394622628874524164375164108284102180771456354579171969702908,172635677713467540361295905217046902946632920986681711175633240831554694009197996946737980155516656971118710433156519546509695997,21073691127132268110509754054815295769852651487632044821244292093695641358544677361662351093202697105960693703827038234844158,172635677713467540361295905217046902946632920986681711175633240831554694009197996946737980155516738080945248265433964031879781375]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 25075728391124832663242735931374376054607649261317049565883129576005039193161815432384639463796350284263460971076340827708378783223863361238233867346314980330617413942212961193020953278508050821408716368152165439458092168494355699071171252581851030072384238097193541099710718084170553733650939991909002474057562259948000722886106805231017341900969374964782164265156690409246451219231962385786946879985831033659347163275933368588879636791529593895649816183787746950989017500697664692052367897196043437793757292545767444414011377043621879903505252827969787503432422039283195368720788495962322259529910561949224865557239771764282420779725025405969258397254737533264242417979951392705837984544018057540505800201329892647094712988310370154793464667172294567632378847817503826986169547992272431346535903126012666816212897449971971220056823977713323789385469846894670227118089115877623978449345556742555425087975082041438176103441145783730193554572940907575852655378778323639152857842699817081560160706300439224482500156231033299496440081757213756071499351812925462546193721396367088437315820071726713452727592534258584189471553660231315332000758657187041434676989688589599592302025452968030678288863657852327476123093487244798573345559299657033740796718366153894497910506126212077135407986332747212692214710252552979904335913122327723477977994227870990389250280376321773883565475538236028552719383598133468473839096939653845318637779742020465591289957655333917214498894547492380981832489642600086689764561582680596802195666958654130506392596337982877000145892853807262757066945274596830005954183434324419224974694673808239541495322242594106474280000804868636450066898552549005408304683081811378372944514908775664299593541052220716914117761254889892406792930049530548385142575465045135959935027183293956422523254847267994653309247237025160905101537949212184725405854975688846482465542074706642935996212875856826660410543401243583425370653518377332198245102348633643113771861486429718809804296593706905552261846262628533759049483555423563559532731936815329319690671162255420226763980795256891126403798745057976846916876822895734615729560090361598893195899227380960274113394813275923681991991148755682655858361980977193496765636668944137174422703013122342212082289055396502812782640765669073954730338734570402112183621016920994179256153172163325551607516502407039410624903703337548324781906261590997354644961865392546850871789975610163671333829917199817153118764082971474931926340017965937845868354871177683785190703232959653378263476365835544015830839044384910017975972705731813623820619347071305074728975540773490984445331007769337632243748713471482655505714756268544768326303535895870656054193321758939680627540572917158156982725729406598269136084537821646597268126596968850698898260279687960258923043699403066019506190935041362946988716328519380290964643988814551946597489042902926499704)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [172635677713467540361295905217046902946632920986681711175633240831553689623823607087466240120747880827760283684427753035791440896,21073691127132268110509754054815295769852651487632044821244292093695641358544677361662351092229062211986753258839086748244994,172635677713467540361295905217046902946632920986681711175633240831553689623823607087466191116099197926369842240305331148261792771,172635677713467540361295905217046902946632920986681711175633240831554694009197996946737980149534563062805808360401609283833273348,172635677713467540361295905217046902946632920986681711175633240831554694009197996946737980147540721069128434551045898694218062854,2341300879343272075559443289185064362351624,281816538377196244543788873229991844907,172635677713467541714221647677713169279937437910212420002659015782124346283494555958046632874035996677761040776983060903050189879,38178554669698274102694830762388524553811105314898020953428051112485551912873117236720524818256741497991434173883234656558136,272548616055607401062404905039802964064686224227396135472086045201742643011572815604653113,334986226650931677965757479436548840506,1305154585060237022967179129531308917505660347863670044,25963385919706884966282868449877278,38332820853851932243760082301042158669320363492522675401964208861090056328873251304662571774678310750455374912813,25963385905197413947661485484055854,2285765245982019345881921701000353498502200930454036495597331600394067479758809047203407371571,212692057335377215059368989879186529589,289791906470754029510015992413751483702,4599946617810740680354914039637524675546068612181995647689065757782511670663181360493892744778127507267295246719364734265,40891873363220765035453339414568250,281815159173343195934980046854309715259,34400779250852296318503267751664956,126832543203591648298614491976653721208934416169170456658995317999534434645436754682092863,44285042363977524740462552283783756034295160848518371062121545641976307008,362783067045703882673869252256191697224890998032808040857656158924509690633537,184143670566337494036989576669806467477095752188162963250532561721385970806919270009752501807838728981990174747047938836230413634,270789598507612958398815019928379529142224720212568028667433164548686922470900657803861832709293986943948829419662939424068574531,184143670566337494036989576669806467477095752188162963250532561721385970806919270009752501807838728982001055817456371829057887556,4035079456979229426366314588910031746810334439197868344466632315544403210517112386893207942162940913832928521620402838853,29858083935002714665163317998558535,1508504949279436751151018612079054581572368401925430994948362745621593872850282659919892494809814868063981178581679775295200445963592,2218308390974365355203092643255522386517815635873210272839666785969631913966567758579403138676578417475712929746327269649875988487497,1508504949279436751151018612079054581572368401925430994948362745621593872850282659919892494809814868063981172535722439591153446788426,1508504949279436751151018612079054581572368401925430994948362745621593872850282659919892494809814868063981178581679775299599566216523,2218308390974365355203092643255526487913326300445990152543480983122891386422189355651489385009478141916830749245116153322996035067212,2218308390974365355203092643255526487913326299451100846112379482678260311885637414381204627590718632245241336171714162682415284329805,22478475410929869877562204183325984799450165062031611724918525600755123389520166295751230798560185660901484048342024831737166,4610033531397017667031889407495883588249569118835136558094000567677389081861696255519239754511755488725717992553081576783,227292201527480051561009624896614946976690925854100903766340892254925146744937967741476176,1366734840804053956537292051786639048023377,289791906470745566143690815281185594706,2218308390974365355203092643253285102733104908976489430886242200628745726047881536207262076580559542580901188767792858194841660661075,270789598507612958398815019928652635072975541488428988383748386959182578764468819643019731039131196580197060489443159486832418132,1508504949279436751151018612079054581572368401925430994948362745621593872850282659919892494809814868063981178581679775295200177528149,2356941875680406098182013352462680673085148153219891674870903461708986440762246731915076882988377939098595948512187440534273946393942,33055370911573847460792849112150731285252735114087286246950740753135718901851119483279455690019286492597222446921524933926231,40891804031323239249034695851908440,289791419692917496797961727574533381465,4610033531397017667031889974883740769068264059561184938236749592767249669244639927238541927639912522306563153872835157339,35537247895951966520913191889476956,8511587904561717303167068572839849224658469447480968239245642112312784382315273003166985698581853,36175377190621843296873086366920133368953507519838,198362965889591158927482790595171853098062779554078767347344122246872583152459503073632255183961585803294829941094400117558628595208613371234,6794624082068899688024753666729987653301794833795907438419020385885540,720756427879226169323079514130029983964519329346423787116087457784441677386982964742165349058918510990551130271678940302381185891820308441847435702747372902,52175932043620179419766285867231354370371510784050855276607307679413503333702266401133954054365529399415318989380146003185818366834416223942555023285607,5516497791230301218431796682088,1263271719916741504847717972698755879935337,7871687354483501998499691075807841635354505588774858235242,12357672544497145865429144470151615132240841948573130710616987612132097006390519935432162865958016749224635736572050297329391978355465579,1414231471828726094334276005609233596810035579252257096197240506058885386454702689097814559765777168579061420944514093480306513386860,1052807444689874501926574651672037252240273805253326667938877774948193968484791359738459699118202022174064,363527818257259353848581314657579216844931646957350314915614858807048726316804716812875845952759868678232526042158277345673321841,5885300754190618167478526868709591219836968913400846458226,303082807254484882779267769953964793203,197679069668032291763992129209913217799481965878646,34401432943640362997688000956505463,212692057483963869696599867879135681914,281816538684193284142797183596667247995,3238213283663347478777183281863611745410051726707499291142211849586286482036000908878266539549400992420719297351095786878,204715715824816203021845010916611595649,117291082251855400330199979598382235847565120019854,119468983399648804599747425458456175538114351055009676971453185711159004375206964061525103330164448641544139752402782659082627554547318496682,2572472061417513208283254842624348873838564673990772464934420502557395219630002660791393031474671478374622809902987451834,14583616137652441967742605646784194394343902881117679263709621044503893794465409081336713755798567020051733134439556317210273848789933503,119468983399648804599747425458456120478465252402116028528309215596575897964260631194457484652677914868129860501746121058794792235593258606026,8017427759185289275647024409441669439156939552179277870726423299417290802161443559373131461794326491492655425081151370242171280774462223781208366568,65678768203245889927854467751153811720657855410400067244656182842317622924793028972665951534040886551201301229232776647874526306087994046802354243739135]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1853843406511033376286176642363194090435601412379682419492755415974339216967984845352789998226350661961252989843628578594014284634213572848848641482281972166718596647852517672885298803929176318987136583018100968059571109210586627349817456198972791492685303719749750924840833706829846845691988292978447139275051034626839101380308308928118635507025948198420757255569857018675191857918696671382950271433594534312050874025008858745876454642506967747949631014677429828565904863278926618527568629309996494107757450020441267833790807084509042980621935299641650965242563585266007758887922595507917442528262364674226545526851835554614241176249665265935417594772865217042166103157265388101609786109476984320583638781002724522385748503962162390763229593710420578870352339384698193749043470842662523981928632082938690730248298546499352959808692962934987141541757213690673951231865377709953779508394939579834720723475564333846746215039050273387956312768156827189707050725670669457815292239923450352328361656490673491323906160424930408800041485479509486410685071749403301804325742445795488588884815126895973384270432896018360576075070963987166302523732387872817528861156420095662941468870747807822119847255493718516964104781408860921542890439617959486537750323893964777202182505777822810502072009264013911468800588411880860304862951610650017282996797754610848809067735141498156701656401666716849346406767885769509715192717778572232721529270145655650473509418253564546557013993725681369545404049037008664864722263176964858984204724863609550850291556393090131541173181645579097498316436574020042573053010974963974451857428604295769695506210811313824647417772015914865080254934867214193892783687079644005295149352820123962740606820409127715075639369207022020349099334277428755625615001691306813537303672035052334640035622621707727119255531308178251403406304385897295563382107499173668145497987313788715213715792211656874634169319156166890006070195891368160559099281734458213231608422433344121085408808110593754439768683148531257570111673800122988475446132360346110488378275991227053616518782718586487498514640268106094601820013956464026691822164796860592509753624593063688457702362704033702550177405059555462161125883209119421108384393594137948208664682159931240858746253879721804429706743579120978988001857116944046272352654141000805706038065864437675059557461710800942191738819787478040967143860229160128628800710429558934753531956871107831427821848085693615060015420214816366816745975805261652947614989204817091523377131531154079401485338488936606792714684160740473625746928734067352527771741510306885270329728071376212483916228718034693552897544855041000821324894085204183258162762334541930081347932485977053572892103816870137938089990499181485747996436536441601607173692367640748219013745639513394882798156836863117552741522176681467653990727737520417927264606402605255940723732438555546548396828632362167236080426455040003315947307916476391302139668766934113281480191318275841033909941689876707705781256215878229424173019560987069501753049086475879455419958207183978142475492243729590634015179961858362460021087569793440840105888893904103875564785550327498186288156346)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1780226579303276607390454790867211229778308457167685456995803350159166722957203256999110565893379763189908829887641152003205377400536,351589567945808242166539005720963456729,4526148175439612583568310771418,2356941875680406098182013352462680673385558001767804629830697468761824444336886100990396286350352318391382452325684668090907105533688,172635677713467540361149157146461561841765038087302108765505080682592803836677242204936272051563631130819755845564517549477043964,20762111289272575087922450966003290431738651733873063818617299257805950811947666861606654648218390558236133861955609922724175906338873091,523346227616718028970491647633170119443988290238731509977483105327742090320510739958283901413985223973920885797134087,37766060430426614562606940521785830356242156223429864351617626040706649306994748970871813723066519276037052642256952001404726,26527443219770142546142685445794401102178846057603964862566478260616085413114818599789611723177059361932044002548376353742651,26527443219770142546142685445026707418399143745187834193036999471810858860840746411883851083855687150372978270209567226961731,14583616137652441967736448632249034514499387168209640600302963131987797087486371377478967102806607037727423382246917831414330674099887976,217312814856357007738000879171947733829049106903832389176479937296829476236265132622979749837418451821752942786038840386868322155,45368204071514473450553965197030869932577564684592938898896620563449725887876945722557822683957651640143097295437896595120105,47374697829504285450218,1780226579303276607391506937944294454077369595969703814734363381649621137567711942832369407074243249690310811760055166259501568466933,671103750853197326016538056162820455387899098166209577540188361867962079336276824874507979365322933586402620299386873,2053566030837822811697676727142852512563888752476859819678426438283616188162097239259844091903]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 32160532593307276958133186843338328448132879927314725952806620721120950975697939796350737896709131267779268475410423742400160346182910666781467646051491837180422719942685556232876686113156793421700971929754409322456563809807755228140550297070011726928533656726972527046923168215317287517635715866733499328941355903455744077431336323570541113280748531866562631695495590533043049098848941946962182346018303278119827098754969761233859829071689581176795450834816274553353015010336211666512122214637772171072392089329774026031868419541386140155042634580641767275725215310324720054026377769532047706236106478414533974849636535379706812766356443116757824298773781609770148823026603519631529080395314925571333827132989565402830907027700941464727348128932549277725031068591912716585096087775746270618818541076351436758625049013308003372377682226784937041452552743862939242523210784734553350124754475435914361337572618632570502197349892370971049090403415926238930311932314633423396537084736622024853049436708076748917870487574245423291156891684928141804670441438276193123699627833360236236675461847408568692938589964405482921019822533832698219313588339422556400756153886627756231241377146478273396951540790932466622063211381404613433624062016565491354072451239354227549904563442384513006681446511190264513035754679413855281199543046339583523498967319658523535173530664286674821204184953807333811036094694192300612486602505755895052405525581174702253748229872498258399811977020348918769565363566704079012325047612486843979509173261742960168159102317613093955038691856426695976877777942744730236455874721119214318410170764321131960450686547294922396195461316144548788130498151746671228729459255222183273250401000950314475297047007738633992302096961064234192012790753341108049218967483237852238363871933672553049403529570388170684043526746350311466221768870576069614929115234135053578262373272624254462967861842399017226823298903206599925053016034618911998469407592405951519303348636797263402806569762395858984249579896213736637542700370735567823174713457552170551163852726610266261694312715988629205945910069667255987107394110066806428723874348088043314220517906907345351257256933942652369479335285491898760816048067960995137305249040834066470129845294693127793425691417343232446500156577707281053858849828314225623732326221632300846691670092219015960272041116710364229875843754376409857045055403455507099581453876661625324123459986905225670759698876508226005046455220998308812902467718290177540025104645761731296471955573263227748853881764179033062848120559327672470734551914513296682387261849306866017705857640147263530708728259801209764551759192244947923319466644539234538480564772795849723220025867204683223162373940348102764984519930847327251855319189925615201595269409030744295553032340665798516280676)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [395289707478435971530417881098306195470375508928250181591428824626435702211470062663960459119930537312868732785238435,1780226579303276607389703202145236948179601720305828048917971992985605557594548981048470204657797646521011065239154072309345382670769,14583616137652441967742605646784180955875449818371462014848457867732957874069625179894695924489026290910363255703696007760354163623567800,341866336271940487758216700514397758089289481516480075394680802586219241837553260805864730120655461001548227921223051750806757818,3238213283663347487739716800143584927931839362931430403285246351106886570189035964586077405691457076907785440448150086079,11585384217220924184958984446707521871877298119599997311767150154586037779295952955184135634509497960715024888642954994124933636154302912,1780226579303276607389703128786881782932539205845506162092879751167265162081462196706079477712327663472021636197771040028909050634693,26527443219770142546142682437857370690305660702773025912932116748723286312688792946065155314254547904164587654928679238214110,217312814856357007738000879168119744650833770114470194566338059961259783112098397699900815851345041091248508477605586900235690480,42269591506854578408166444614394356,16719070885378261759241837284626283127354759497332089420086304246702717145631401562233302583786696334587086887299466136994275508292264447]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 264955863849062084812091097995730790257348276087711592309404164660153528084582770110094040257334826852031961574505966630911247588470940423490371282544971789980737529470945595357525599451230915821055630776562923342347657869894471757881741312132968963895322773124292744454777419488195291610381302334905318732771631937692227512706579163360777812733190050020659475626253220087167297249200147330928368203523538912442469316553219000599913576462263985494371608152410070400395097623677887031761939555459968845999365991190761774495701434264808598289741074180668306126941389622702143805580325567324182996234717962321577312201423595728413463422283522954668520508776237774405165518873329470763345484499024246349225086057330088720012079942955566572430768997419991236030206694254217159767023782271884633275179517608904547487549686299148012104632135855727930350326815757233429835894621265082963806096624778972993454820212514839057606599978038614238021909102046646078760561138497860882986161071612112796543793320870562808944933883388139066589164222350432276953318475420463540644577701950429057514933163611100239987846492144487508091756561881390852514923401047688412351253251611099890553722883724663185899759636042428122548641657135904757098911518640708165885832862284869189882285289121030713254957007063148106938786720548102850151767180182268489428858019842168556890605683891688622495149176640784287132917595852810951435934814421326523526595224479516757251000536323796700504766983267373941359386441086435418863769596528272580495827609155113247326666281410978132927856607191670685332227790080488219290389303706948495345104750933478007813770817756904083981267007092627238207566229122641635379010225551923628309872901337251701039248992382097254827740054258164484181711251701276787512988558900567254475537694436156300590034378126554529857076663340478745881649515660739346828066756144348805631932370653868113021787453605604499071534747303659788587689971727248335458726269398615719127312637197309640571894563834318090861139591876829991064091447386983893341585770329079816979595447186598066924752347218700690813459849220391920166257247770784442394303005680104052728354724271550327341569394514863121807812270676244867561271832900892433837889736556315006598857987245281992337776997463242149355955337416607198097744175802575066297523335547601359117446649112186521420735788691220900396027962790913793885358561683899986158890282833178400927493716191601720941961493944771451977546498969631949238358973533465224330645621172020118629527189236795669099719390336859968467474171915893702266490955430105083128173399750092519890876966127904572929433158933142334906968614310351785928761764146298494923880916888239924097025329439147117165172622509754511187733314532881864177807104545490696678968836886010694471356160330870103587954461)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [252573197228347327122024266126348165910,1414231471828726096796751031089985405520015507076649154410342175154715586729736522986057746923530027876532305898881993113773359080286,279013818114097858700925973027316257547155253515259020871359783286024275435979938083545951,24345959507877440885630810418382580924730498969862952942859325328486881863146946339682,94907467507473810509993739651610298838805865979507175552760517866137349260491132899838304686241161687181524750735273475543589265624304558948,21073691127132268110509754054815295769852651487632044821244292093695641358544677361662351092229062211985129909316407441597285,303082807254484882779267789745174094694,16855311717508933604717049120468835153855336343729451516448498064210140094582825200514488595817321,5890275649405061774409083740217487039281062110071614580906834969855679032726627455400813258722204779934753642,233962301564917945138746848550918660972,34401264526974473646414918148334446,157130338400843564443795387540773098955725361029999,128236085328301672104968065522639108652647154084896549037724502284258893177698536308406171253364663153,150928811597930891983061785811664714977361411669725711838393333761275980400670211497641787700860953472,1924952130431845678145255036752474101682815937371508551688299474460598531003468796233852148649726881575567253741023161816947392358734282478191289570467660765200669145670531,2971918885238945420609229787400217398038390987532098718189817250624845519525421959,34400779250852296318503270167585672,2069079638509540655680998134474088562205577,38332820853851932243760082301042158669320363492501282637466451148967314571399131414176700602124760360296720212988,65474605860250298820584735989992566780032623721675967982979930813242113571019746028280864218263960974988681626956387176852838211630736926755972121207807]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2686230730429885099934586979336197879348555849918699797727912396304962906416955257231351772676426918583698058358272497715844239129021839806445103086984143376890430991995674734594809755071762972376823929198475032187608329821342424269647772264739670284457384230007208335161817604133073408780236999810043537084364697987373232578494839195692043154612147424763363223853522398649359765173527475307728576784838269249654329354515683572428088641544837869554814015923482183365024435028074531337987349176120666811668184083191462595595718127992085839457405216362216549211783626077853669017784661240075452407023670028871822856177821647684003681867139755506136763592621622679002886046954885103217714125366319629266558755037133021707713994074268884839347203669079933364038683153980907119681076070461959740337911900358858386147292572307683041312220179845580894013575009350681108441627635703489094277234797919625482894609689664630322228564726078007814514457990353783332284086686118257368740412099509695895835355845840050332222978168726782700021598355626511694160609879409786875155511701367907190221562429335800007032096002321765492716497613331630998577078824695319181539603279204620204067933819972259410656606215972003148134897594605984361760574776945440224872189743634139176355512864689320409640664039179237722944573755849412727748450838574485202234660666240963099692457835866399468203759880662200551350966026129881354721704182961152789385160399157760446847019849718917075503344333983841900023782685013187902259284327303203416277304536155311419564499698809404827353827783722164132327089452429622952760148587393193027675634361043956888694181765967396779846203716835206088654005149052517961389155325307887300310236362533521202373699304957358981717836177189843465542792734214977824345179020637081458324948064311415414168939774768299665424818664980600455297704308796058743489996142818119423871580336857527878474232395741530571534271415717768650231750550122190116479429677700786698218696314760914930331300479683266344419136236655807056239961778884358114783115492467803321355347703675679685211847913037897399721569215665701261015088069422519462247811256893355006146878518227012115173657284980087660410367129401173627928841737724484833083342516206175541223741744232320031995642214721004606978831180379890790424072792874404884290370561956240680902402265614319356769920209545520141124791218343801385570279846818239022479444418693664594572823540646917648033527981227398481202069797567484476701623918246498130328621840251341375476127195544390265272607353030132316899437443132373603348674428538228855708959645585430486450132609930910608931511802150264102878780727947267568168330162719660653108562075487074030790293500052179919917629099488152605723825536774763045466092889422901178105151802962788970776584719161884672710895132617121852283288931913230762150530683295775510538764694081143783598956682860841728668504049604)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [101246415106590427622988796318342677286040925285160868466041911,1414231471828746280474876127774608359006912023636671586308693983301965525690778057475807367169250748460698174975716107880881484571718,2572472061417513197083711113011215133538499692463440588196915148799482128978874931678292700580387279127190267413903025225,172635677713467540361295905217046902946632920986681713889731228665690662722848795935121084795712273893920798526666796993146365005,172635677713467540361295905217046902946632920986681713889731228665690662722848795935121084795712111595029888056171236618364101710,4952056379684330959547406394447,2572472061417513197083710211769445284405841246048833596343297374718691254017108784429225923499478533562158649673309594704,172635677713467540361295905217046902946632920986681713889731228665690662722848795935121084795712111585126367741888194419171107921,2572472061417513197083710211769445284405841246048833596343297374718691254017108784429225923459854780898469563843139970130,2572472061417513197083710211769445284405841246048833596343297374718691254017108784429225923499478533562068557889284449363,1414231471828726090639736055538048228938816888722896592773984514041101402519709684991504309622931584716347453565029385489579681883220,349989392016435062542046089149068065949245919050241823783868593700726517856147505821787050737552301737043801554716804392627053653,352697077264599920803353134250770296128383064631663519658058515166170483977051437094287025743513375543779535159171300068241286230,362850896945218139283254553382153659300147360561994879186270720661585356930441179366161932015867402319038536175875658851794658391,358112447760929637325967224454174756486657355794506911406438358097058416218859299639286975755435523157251002368080291419469751384,355404762512764779064660179352472526307520210213085215532248436631614450097955368366787000749474449350515268763625795743855518809,2534339887034634952749189043780121823212594978072292194009353822826610801541582190886297884766593591391710156574270554,2531876961033909702747768433920346458314637990280521843327663603955601087808108400553203729772191490913765754237199451,2572472061417513197083710211769445284405841246048833596343297374718691254017108784429225923449950051658529036601357608028,1414231471828726090639736055538048228938816888722896600184678225229337911436156105053509889103852893033670055447897683887139397411933,172635677713467540361295905217046902946632920986681711175633240831554292299212854105951825862386039868177752243877438076347327582,1039012195016774146992895382346315336511698306564890483560284698094152222023294392632545289311,6369132329543478933076939192777264937789491062506207919507727988209656168664827441544672125776988285487411259868767454548767345954889903342140630112,360143211697053281021947508280451429121010214980573183312080799196141390809552213139632794398276644167955664278296102381046309985,21073691127132268110509754054815295769852651487632045152555081624229817226910253410048960546351536495057631320603980309046370,21073691127132268110509754054815295769852651487632045042127140075580796627954159613616553307133832556833211666668843069187171,21073691127132268110509754054815295769852651487632045152555081624229817226910253410048960546351506784498754632934219243955300,136959630461098288813875915304793230035867157403214137614945970252840410845339530594182879343351913854138916614866425732310681396926891533413,314022468434755028940882594210137363819072417730570507366125167812340240968885349661770742596546336951191593023546472,314022468434755028940882594210137363819072417730570507366125167812340240968885349661770742609845111352839263244887145,126832543337008562865343674602821696351525672188091537008164320976874436147108026707780714,2572472061417513197083710211769445284405841246048833596343297374718691254017108784429225923519281947413428019770756801643,21073691127132268110509754054815295769852651487632045152555081624229817256842538540843727001551241304409249652635413040440428,2639754184480729213860364414852758646415310974199311929025885951203966084718388265911293361483412769524972525918264154024910855971949,2572472061417513197083710211769445284405841246048833596343297374718691254017108784429225923499465234787757002003088254062,314022468434755028940882594210137363819072417730570507366125167812340240968885349661770742608636185533224634070180975,21073691127132268110509754054815295769852651487632045152555081624229817226910253410048960546351536498687065182671867524260976,21073691127132268110509754054815295769852651487632045152555081624229817226910253410048960546351595919808950844891867616748657,249805037834335306873685420386085549321175014164559203528946740826611542927842324941453806580849589229315619543876239573473404071,5497681926989392494726111622871918920050405485120182140629539721463716773276131194439446792267397921343909881963775894696,7358114763638707541840009113210822681390863703139314500098891827063309673423257732565625132712685219329713481,147921341851363701367772013247669223400607516456010402474389094646882339483209558727497716581268890955,40891863459698679828946869039146318,5094227547768062116816146470353724378362132083879579731862706244673179400312451574131845222736120511029159615947585201491,4599946617810740680354914039649746394080794646607961321334396315271236957971404022592120287963773809574950505750393365844,336186698183844252711999320936651247433255846014650843168571344556120281177656975166037843096331943945822378142049626,2572472061417513197083710211769445284405841246048833596343297374718691254017108784429225923350907593042067337191406806363,2069098250379591611520187693850012358714779,2754042663436009372873388197485945643631134085901815937867856408291275147030826928135806854828488558055708925266613085645,184820591878378708602518183750967679102374348588716480936147100405033509688283078113278956128518175973136620278386476795771856376,184820591878378708602316337945232025021880038583518375458614695098174917568956138197370683375152448572868994045148944818774320639]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 471464459762237411530057683956220901930471665402283774406478756547503987317192736329149953503033833372538924081299194444056936821176725364572770252242621774393045987582645290644881780612385110909335109134363645628392530219754518500250870854080200752834286282898861809154776092528290304321002024153669153790206791952240427298025131904106183357416269315985619005199452687194240479568951879645145491417298687880722297802615075511304038068465402116749394863627643546713503809249905010812475415194951998461053110332464403158452059596024177261440736863850577699452205998178001999832367273786883413026977192493798072520306261712959695763333436629950182316649750585237984377760440084166431044532856473235502105792344618805209548288728659628280987665385217190721911893608522488367827070679049633132502357944411469651735454955743178857328916054261544254909902184259687691783658551756171740579453019702472723284519245702159493010133852471666546553563193293465733737314616886572384572113585658215755436542281376949083161629302796933065633226093870707894486483453202242466723669708904252212905360101442571830244656753594580787611063552685812965510650186083324135540518552038688582871601626351318613717572139938254657652224731326098328657884314319616713037143790279930072595101188557581275669509619288761419628354692653911936618158894104938918227823132721022489931057109964583641189413232758098386519586011748566617238253325158696936988673775407188926729239547861842083020028378531892020347873895816542075475350505222028513627408805250258746823497382945383683252237072362895692539696890018820962643989601252443483607830661589695814481432278771142101461999199283836983252430491074424944136706455563740724498719683694354564369017886750144600173870850420393130366983804051701910407538301813126302066238381400396629440910715737989934109111348799978150461376656007038445902702016237802781350110920585611648581364102701428543071725267651922491975078821354776819825140896286543261760350440639311221023385472792947405138527178451487629711883784453691453088235441712345209387731976235329252060138478468054641361304534275888661890538991075917327214343296296498256288231899705542066411890165797168903187902513994067390283275853450552253031016570621670029583117521371403849174924219439732430198696092262769889972116691113336830382532422849396970228695533641866144415239406183767395468145548745034081616214658631294300098482548223727695427100730863621887744706104122853858752298770737031741099282167038984980656652630499039232057945208381563964431908080296511020273732209018344762600625599416907358175930634748602907561594540696809771764951833994319008106894627008645911201694348922960473341224353107370140406428057558355577972689388670411050885871562112106315406763421560109385749781286255623638994299381094089636127792346557609053549896505041880392951841537459200897247128055611010693039394525764385554664786891459814560645991443305692071457030058343481704603935982181132244986687918375997654372808190392825013)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [503645224518520789364185127288246931432920312741636976474235221609291882415901899478028515757039322815456874074318393,21073691127132268110509754054815295769852651487632044821244292093695518752908155162044218765470027037851674153684130664130107,829421885018176231448200220025193263018635926357551597799462414103,172635677713467540361295905217046902946632920986778055621853767239881404022320986146417889162937579000359818676232220238504109848,172635677713467540361295941055423768665975572557012703283121477934867722067260147423613793266754997799960977204412186696662230809,172635677713467540361295905217046902946632920986778055621853767239881404022320986146417889162937579000353772718896516191504934682,21073691127132268110509754054815295769852651487643805617902071196274585451943479754201402485710123960289644142232894462600987,172635677713467540361295905217046902946632920986778055621853767239881404022320986146417889162937579000359818676232224637624362780,21073691127132268110509754054815295769852651487643805617902071196274585451943479754201402485710123971170714550665887290074909,172635677713467540361295941059525164176640145336892407097318631194340177688857219509860126166479438917780475993295859816708810526,87982962335773458423478782624296390675725520645250693347005863394759725155500896857680825024295291477086407011411147648996588014123440263576999317055263,314022468434755028940882655325693170169137902206605668727070949641301115798020284387077662725552214329815412984882976,172635677713467540361295941059525164176639150447585975995818186563265641136915949225102707406969767328367402591305219235958073121,172635677713467540361295905217046902946632920986755823540720202530360078393199318068110061325881776012064242820102711912729519906,21073691127132268110509758429617159260983346259400964756240414785966674075692393022230443023815906623700043993591925409163043,172635677713467540361295905217046902946632920986778055621853767239881404022320986146417889162937579000359818676232220238235674404,561516921119475180707386967729189598844839714372684146940764691641976721089936505839392191158928859704664654100932436,69726994941173321810749483453858997670579729424607884446360008214587263851823481252506961751351666594,1414231471828726090639736055538048228938816888722896577950787508905590837604208221739736452900238218665647992816225050227627836680160,4679299420636222197724620271498281024177871437018769607840624359180181918135380727358206305315407668881500158,21073691127132268110509754054815295769852651487632045152555081624229817226910253410048960546351506784498754542842435218810879]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 76371619367463227354698539147530957177062750602836124698828246868039291949689715810332972711357800784148140293433258563969652256374653564682584178784146838443788214562967954284154354857802492073056342084133890463517746628692523207011169357643732424049699466064836962489240181770562278474802998259433787158828735888907656466571666559738024716111636805619087612875758536030496725167031933700155939139408125630491218006203286237999067044064477928235422014617157170987521990124348703848933079887963044783420968913131754592009858701250972529441782291074103077838295629610231720402558832991485664009821006196102843237526849842349803540000093512806358594272451898411973140997664989953272012821699824882134993781970802967786289058397963823649387104539487213585962612081508131883422109782852064617722661828140851299646413527415333728360678644596487282653341046110938373111239399558805091202853134473592437068817073810489687548022170869924530795966164269956276813052493964728346830666894570024999674669425339352013649762427565451084979044195859331734647585532357801872888396881938153936179564838078809168731869998845354575451505042949485657386920007545857676825014530115035408214567602869884675171812733750776486750726244447659143575028273693443084496398652346133237802914586927470216693074139542311811240733061588485920495431467565202139880570557274489991179031738930391049397451082360955475650584802739809175432283276331109864755929684681215902437699699916982860403106570966719500763802680328421445491734376192418347707954112469838317887388235214507177151825585155391734843469515592917857459391915758403219093377175398909097714885953960714711769606622695793578453001770505855428692171442756530965841101791570044478771732250049384742271721317521673143768732939309552646938663298757818898093189816747281404902769586900331762686098412659297444943864277502314188292818343549599122432689854219014233549582843566150299107377377876192805072676581777336836876604929591361968046051172185911546132942221430156896108117708266427318862667042112144550162748486810749563070307871713440459352984729085147999426899857770010188639235117447798365192066248199034029627573857253292310831131427851974408759523616536722490748088241853335559101674318279064077681866874304390719562713577417592103905579614072665012987144378081614368718290784226609479269148249664497257387191923096292524062854566386830860938383881257290635690877415577529076321465070617193171233899544255997644045089439787846649451589238000251855503613766389313056879813238149551043423265894135161051033041590903037253716667974122572350729510930490284009943968971794939901801836981986745655538828575958809748531052530544478794735974052412550825564808964641937411834644237108646113846379175675012957157415219705224030031245899617193279938469439798877120432349057435237357662566484881056899564969159898843064635466245555865638981827355633142546)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [38332820853851932243760082301042173501563956829618131042300194203315941312781431703701889106388782566277057193984,4599946617810740680353546540666997343821768741476280841327301581876651398699818453492224051264045628038709967512248887297,28559851261624356414425208422180868,21073691127132268110509754054815295769852651487632045152555081624229817226910253410048960546351506784496688471477382730065925,172635677713467540361295938815679026484097290046901450542471592261049415572304544017682117023408498951755447778655821175430686726,314022468434755028940882594210137363819072417730570507366125167812340240968885349661770742617098666270527038293125129,1121973292737317181963271498176866140453823753447130268306064924857168996785706856845074076209061781347432721894232283114209833162719431237937162,456864139551023291455520656623663149579841314045990228208747696725713604749325,334985658624599975632998432414508001294,37971137020589300609477045115299856,314022468434755028940882594210137363819072417730570507366125167812340240968885349661770742617098666180450647699204114,21073691127132268202256426678215037753691139350237091531612203104754104875924886814634582082028970199826544027116271262869541,172635677713467541112884647347937589278237813435636514310349506613659135485888462789325409061766262623045251971622108749403105540,314022468434755028940882626807189501471500450855028914147371861177689255848171395839277838145541204280604487288203752,3105562693093026110268936770887605240221206760867048752587096667276735705972038990805507585433016680822710377525487259784211180136951,1414231471828726096796751031103425514678160966731271341338927008643819354618845154187816509228526749437137637522858711657282472618495]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 326289780076643331714604568127739092880568120883863788908028388673275600674493428704634362835728488007828114297803839994209526558169131623359046216596316132249581739798317971004175246564150265723250352029288865607119154921244401268165461579570852608532166200624568477323833610551913036531058889451606941355825182266502984537230652109338091457067546354264866985949324982733784384225383913967291293397880642733675151528293132379022920797885326643083418750167334802593309378835011113635796355927396046751958545620864227208762318396703763430691828398926184658589289979543968253645693433071497662535750971768227985514820754596417787479345909297063780035287205260475859361275472953046462722931264404763211677596038809888573408990470281146137055824362393093179384570480142204335238457851685928025472784047524298651742868393702567250481950134745369053787932386893263153134280748513826586808085796910512111004262549888650032306299330713322480775042856089638881768196160463048995695514507469365611275771539669832033899431159378341464586957252079513360814698612906282178077940462501655228664833153159644158024234352424222599726036136029302489038134884603482344152484245920616713329613447844499437403515522742999348879473086376932267540424426772263284252347129293792591515101005676811548265743346148142475959981229854602574972315574651890510485063344718290628298216140828452008050059687582031013140367134165082472142262701367367698782634414778519461427348314849241576178967705509920692067805381165504003308142810664265556311762065714323113171000182810348659963275620210999101879580168753458962314533594278785128398075922590621674284344947305056166736472108047395074304844403651017812616105010544935195898891397122123845744530768938384041761280260402478574841476222467788485484930508568214617818596982804459084931250912746725387513545956579103710918758834300824991728178926254820708542634371089878343192545740543537958670413797662047879110006834542201452417085796871202252935980454167814327615662163358788301952839893175468797508116796944404649102869941938273738241022052340308878796294235874239412368667477319597614465614888041247393491456174171777775362309596794454104866616850020324985743531376429721384813033086748263376025919945525368650616099631258573156024565981902652684702917158894015715794073249661802226558801242888856216426048285446075104304755518365820284071129433845427119460446316665206789740383699278604076188700923774269771836297229453790186014110097987454206793155493704436164910832366942530046478945665437387317761865099537054785934365393854117864822082071640719913840410994166219511859958024540395144910352267408504024967557750433517622240325786953594505747645214588410437741109593302539303153448616868223491359806591992152969244791840762)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2572472061417513197083710712428078450025577694876513638220393947500726804402884173714595303786333956598754996916959947465,4679299420636222197724619907247863731853670639619662078430829363728899595859220492643379479270854192904907466,38332820853851932243760082301042158669320363492501282637466451148967314571401789870168270433427846116648251665185,2572472061417513217242234178535746871914860059350904341061284879273649068747645141095886415321254558039539227341394914082,256318839321780670699285283,141425327583170497549410960780457129894935929923277019777315446036606258631504957631310544461259191071223498371188913808812419053633470049095,11585384217220924134520717766967706772961059541165663521374228062229707257677637265779271653938150278677822518543201738743175832118864749,314022468434755028940882594210137363878363395395411874043194248019080159547176498215957013525993036560529476657720201,159521964067181197203597397593489451945,21073691127132268110509759523242521654478601391291224883524322064293923871899475220620184056879169329030117726733320243489790,20964089002188392715688439310710868082719075327]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 215300470719138072029240106961473792169411544730543497033572149592669148124165968771074991672320068066435208479065680530990775508880096329878348208088404809069084356484663250720780571546286798251482301937513028623511917186216197623056010935116902043305638039797899105212434688046937880730444893375934297292121392261929783260025362003620246762322975532207893534824025348463338724526881574925750665713740943554393657187547804565170513454286043799738766285308591999606247394587184617551095244256957477522259065809793855243575825284568450528889103942331986971472656189506221609631863478522254616981414620389352699957812058690052113766631707494495628217767387127277617186954332973047635785954503322659320541018763845666487056913165195558011666537597338853727252615854300757100562545859174782386838831042000521277947687007395834451774277073898793022325156014663438833691290846134348981553063012721539021251580635498059678175730850945520825213325038699638201597324466723619897885052328913550189371425026621459486545307762427842382313873765810266107234046708856659804188722780879619716564292090386663929529080729336394584676207118374308867385017208630916833544131502344982764565856578821818822840848257385362324883635477812456425974392135146007992462990073612411936962028846472125097867386417267868059609858885441224869974105975560066084458348640988564943626607961897580471048983903670538423083787905644979975320370126757551421987340844438469279163788276220323820338022092245532446928660520017211445255169130896563113988330716618485353669618440312751337772875659509206690794648984309800673038503135503830360664875431166912184257931957413695718943224415818482924054269149806107239891949842687824787087778801269464272545988329461357554470091925775167167004105419771595695457760288288462129273274846080289468882564741264996696692138856921217343894393830818063241879592252714601340757409670485317502622449615112801137697719766389086891585706750787440697304046307379257406797782679345617831431471041162888712332086662761426412973830883506869216136442427589863978168977260057544201397962203001171704590602471379984610174726114279036826586158810451088406830323326751183656782918050440285274156711425255473773479416693198219100135947599237101589284461934687378816367550417147552292432069950158829815563211026314196492281489127424090184964518990733353384666986098207431014766791621874163959194523475948018277875921600980120152612278153471616130702997288219393742966401341204779412938343289027849631631201846333519287415318782703686414720082804331741579637330124297136800601385563252451222155594221171447977431403598623386252589351102500359364459637341925322629756038705060206493802089999692039343818120673503688092241964353221527756509628442547760727991672869633296618324371522703644148037098628)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [38332820853851932243760082301042158669320363492524322111872188820705188306963669765084698503824300109214427229265,28559851247114885305740639739620436,38332820853851932243760082301042210555032512770800666585015396983446454359176524708682381733849007045571193711718,38332820853851932243760090756083627379425049278204507880181618064335755216278144690990103248105660222769320799336,314022468434755028940882594210137485324811934348231737727251230101627976736309504171816614169753715690075397329890415,22897837859489859406803927247161572401435226616889458004373203627537090487135207021994860871712999797230219179854835339924526238858849394,21073691127132268110509754054815295769852651487643805617902071196274585451943479754201402485710153686567360678251003178495095,276881890315983889486884320773915845144432739592848697209906821958254912648054342298726844938936102581972959890388279547142450302,55769548285037022882753986038612726387173806178209894289911985950378339458,4398208346085200946786678222497399723353985381430832813928877651119671071165529742732691308348508448865233912066813832326,1708137167256135421040664433337356608453464345253832258249390578928017713849812622690883669883891799901737580711150986524291699420295,295158765741096683201737132316221082767593095514665999994516032402315419016089123568346819221265310488352056101233157678078995592,40891804031323239213010296879459466,30831689111159943445793494357421195,17263833933492492376637080173395645739127921133212526828263343018049075192038738469826138664154835807673199095337575103549733329539542158,48481304142826187523222883848048187509385435103597966087660360370046282895,50469007090701869894004093536383970839691354487583037415547167346500480144,2572472061417513197083710211769445284405841246048833596343297374718691254017108784429225923430140592587865782999331220625,38332820853851932243760094734669518657718186521262491447810294608994686053097791873539315871178642540243489762450,38332820853851932243760082301042158669320363492511157673679108107620379668012687875754185986348483024609429531795,38332820853851932243760082301042158669320363492511157271944597042872810782522164790463535355797734578911220706452,4679299420636222197724620939290712726772239565583800078425248517507532842308341157668722153063755708171922581,38332820853851932444021105049375500667276460740879718905133475056302212177176886679011421296266786184590759406742,308697191981920974057205398020732989521338884761572764743831357670694455686935267208615388881650954574962108461803691413378018455,4679299420636222197724620453623489670339971835718323372545521856905823079273460844715619718337684406869798041,38332820853851932243760094735944461823532304106028998081206914886708895298008705412498134056198374159264461728925,38332820853851932444037402831098621382842363221013286618144170043876250912454109477192274133772830911176770694302,38332820853851932444029254687193283438497289438259649105499964170301587167451564915394856608573777564352037104799,38332820853851932377271510177272086117896510034904933956352847525898691626551333786783163528142697018893042560161,308697191981920974057205398020732956166917776382434822443206536083056904744154385730599843547822483353163581672205555121745144995,37682762693105587653467455813077757503960941344012416478888048757702707717522249935512039578700195710777715511095540504964263,341189414959899274094950496012316024269862973526960036228738248725163051972983706008510257204391294953533872723146695302480768168,37682762693105587653460736578851211875081289847171633241244140342703887541312661782159816995529526824371688262745889089629354,38332820853851932243760092745680181738272870949040274540511795031563088689091765890016320278690933966528355347627,38332820853851932243760084788204790461985343413617527707924470470376532335162396893678476746887205398179561450668,37682762693105587653467455813077745287712962174013338574078505279195591489917361749462708371143067307207830895225703910976688,37682762693105587653467455813077757504955587816831989763198813253996349397723162237106735013581123664564034505120607256030386,2572472061417513208283255209808239709935443879763830510028714335103344683078672885116539522892196202747362001051734617267,2572472061417513221721723662899509404813919482272572544645190947369979685222312213453362462401391376638937488260744719540,4599946617810740680354914039682342947741595371051924512235222720293411686477677188767055429380891632491143769763136777397,4599946617810740680354914039682343445064831780838566667617470867114251786933827986114772869844868525650640782296512310459,2572472061417513197083711012866446496557215470664938606856379614132055534003216286720123882717857255605050232707091639487,35038538817944593257659794580946575560952033270169216909519595647636925631821985293123646044100438187932446803065436438113472,287035709996602107966749037207115281587429475327683971798499027787855845792495931097757056209121192103600463126209988898559470785,1414231471828746280475477391371779323624134340463558362431873992630645007294333719563386029425744943544440660268207179002313575607490,94907467507473811088478258453855914149569509754718202177846073376989731650911895479485444234868178953334682265596491633710020501954380278984,172635677713467541112884647350124840003016846470575723834059784997955398072091559291981295750391174618862648518453467832087850187,1414231471828726094334276005622670971270580573568391188367984925962748807193076474852776115459593923550667937437048124912451390123212,308697191981920974057113651354671642355408464943877989007255305899230667520233345025557957853019944179713672808452850127990795470,522114914923080701494941041409203925090808110174001202005979145901175518668402335999198841951918039412004717477342416,5084118469952036049876565270755121401420791630655090315323835680101970406205094131522549932886041417173116023819819134161,37682762693105587653467455813077745287713326491135921881161278288261031841239961114944558855824084663641060889683884045872338,38332820853851932243760095730590934643105588416793494374848595087621196892704140293426087842517368184331212795094,21306874337386805705317693855213078695648079943929900835296680974885756658520407570585174387306003087159216846946745329220080560236506330,3061199977987093072514930555257423022251982622639936186316529594857583749786322294970215766933995550770997470866180589675897287716059,4599946617810740680354914039682343445064831780838566667617470465379740722186259100624249784554217895099892336598303485149,2572472061417513215002489436329430125567571891014407687888885849634360181810142500795797863417854992375939170583726632159,276204969003942674921429110133424127138316768805085191512050436017695910253935653842652940858302940399242094589936967398440676576,172635677713467540361295952254147479575366985107568966987806415619261843836581386212130714190663923917963014862851495712872574179,141425327583170497549410960784064656458620096750692055917664959752175267356379132395150109549259481062724855445528868770058555950436395887854,777481973821236555177118248760713354293839110597313101813071550397589028736691066552112569844679689291418731459194134134144291208751174882798837,3044700021336636636791155979587126639362664056029809780129760340041080689112900913083822203199462563262186652367418319790128893111544,21073691127132268202256426677948006781625404223328089929872877691973356244081657936669811396356471552869318553292184676838660,21073691127132268202256426677948002702579429892086831759398327694320332054292200504096327394273833588203647845375383131237638,94907467507475165426894317475673016859174709633558025913837846810091331162719850706489307102481168921426267149657039922953519132400739790087,621851243107704227001189247888005973710418949004795560378444025385859671876230575269411059706988713954994115064212748,777481973821236555177118238670105228397123447951771578282767294966432829450810180726208967295184548621554490480282008259222824031836821501619469,21073691127132268110509758429617159260983346318691942420933462261444638722021571644751989420893548786177361188799379104967951,377081283561723741634236975869447755239761216793926411044672780431628089550687294368438262427814630915546449695031833894389394704,2384868324317068057382035075080322258152724,166838073610385769698006578824107371797,149841293847926591729035099445460216919332862489867431047806468556240446653271632153795691289731575064,91717390501349158767269027301491350861199037508890,19536819531408353508412419897233631637588978971,314022468434755028940882594210137363878363395395411851003719842281408421673440931683601812951341329715178224096488936,4125861679255722306471405497239647077696644249801486560455985074106547631786655212356043792781522835250984916318781812202,36030122771129966156076467998698739278911587604105597830184928343048950259007326101162609945809623134832944372009430822268401,314022468434755030581420892564484101466321528721114679567772666592566947231030644104390538958440044898872317144313334,17263833933492492376643237188371164075211421351733629521554137239057644058276435442294390346024239846783246644214999443740819096162381311]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 583893254210732238491393290004809904705171956307810137950543729436873771623087082302609843855702256550313569648198931901489493228846396453409275360830267862996171427216094116081193821440188108985685401634744022924964571807106134747376965825943912273037917531002955799994378928292805489873796572413974578093205424233003128580371201379967195171488929629240232210241029076054870308400805587029531272899988420765384980910126035188738028935807713630667830960845929820990963426277859134019671111256660718723000438479060793470713195933616920408737831276817431098819871882903746327953283716738412541635369163981582267172789112944632867877678555920685969546979643509820154955848781883419777890766749592442893471346923464997026463071340633587940583736306481217475116213763087952912615211513030592986894390020608884277745900104503523365165814564232071434288327492271188927230968436535116117322329056090286727734812436734515654107165985970095378385363515014558003466512870761098979551456232654968702176306734108664128300805537057072311119124814529140184948980693928469244884374571168645533993655316439481334800694026627932425842598312915383150095653169578208375351369191550119151696946515288478877728263048499563217334972023408031384671999939900860102919362800271977906981560818056793075336245373352734091840019141295386626872536213763412898302317432347485284612441314116271145691734770058393675906416368669767945036059572388045232985148094252090057607982105640515259546085729937316282991540199037329774056023418673896769244259326204517500830600803276541285431254459371635025244242083260222855906123333386475407810218383666256310448049281881616700857584739437585947410692784455866820343380503431333958675770535249414791174885117958628507712329032205220669379114953109689577299031466078762543966094275227490162353124254596935501978319712236004723447405953366253450564242118454452419777549349779535642008961087888409438816215809463592619344333592899139413091317976910618099006828748250666121922346695674159530453555815876778904064987412360988228871624625134388074470599059831248808202989496790139097524130863834186376955160732526984942641697320740354425142962025873172517971736012568394324151346134337605183588496270639332439443345736449576673643342836954061172982576432309503913362232682148601211965067727963984409378040574281845947702196975769373677927519866101186996575037506642868065491939575263458625784453143006222861419437998903570721284921686657528131844185431850543515092488176396696287388879216281815858117154822965644280632824464247532893949220775495555021279914402077544231010898003810616415667940818315062055230645013619753169436003890043398985275742742884082719705077543288635891426402079054893665286803839677911003897229491415609346030046668034977185436288660793543221240039035666432554425101214627166758402154631794719923259643986265336205549784412478989840772147137227049567460280854719564751046883426777160071928037121956988590537806414593366927719913064459228662220212904372953786522402914055820534891994592371176346408076703591500511718790753871022988421683078399556980693036329487879133829874065200341518532746780020060170322615463738621121254410877893888054470379457254094266112052713385056395739011064891934355170267160481243447395722802048938201040161142337485082620989313800153758630689786175947052)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [571203542558132592495681081727775315483217887468655148706830310061086931398468277005614335402016862482322]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 403 s15 11776 (Replay.Compact.unpack 403 11776 859901531562151994235498280625364825215641832234512117293936707253567222510732179787043228543855836901698285405545769886168075856287895907768402776338642764782347949674227218884295999611723031368407030219575745521005992017911261809569289815942903657238239764528883611311924339956784288924165830414841021992044643664240807799192602321130148574090577913881520203875443505429288475638722678038386281086479564721474050485876252604376780468998724206737867742844391650853546019156063830459075243328376062098754204312052652716957835624953554235887075415666588168824354453275144239559158274349143546541545675870398312718476088190183958757957142695644297629918278466070839811815257086651923945620577588758838701588382073921978595685812404788810863227863628688647775310092965527925386132309046856496725504213711205629825482178190176714182828225039143247937258280499540073410782365235863398148568368994160422154728661892110848256249442768318346729868026205225700962652306775025777182098890828874735064120398479642915568751437054195428347184268010434039626201236028610052439180137686983874309106578212090699800260121263184800286294523623662646650458015371039649336689631858224324754713934622501338810170695061724390214831064488081993645159105751126521301877464625425295478346658719613813078739754327312614798814234490757813464045035939828274133452920453335312733219169269695327420196148552675754577854829123777293684643353967682005350023986273839790568282345924242568797462617299140595038311274097218975465503108078818088872338295877054390191221932327590177510165804586153915376861883271374456068908260200319192571677134712319667488505173315832427404108422433937206535512608064046849870677027352706334293806406392877249769079678474761369089453059579707988863985707396323566598040523409556043994788287441329444023686775508337437510136009343594351180979956949474069872146831845428283088045011552658827231313017968995765447727423473632674308917059066149588889127206707537875053394703669779649320441518072351960069713814835287810334917401908797340642299067864535482773594820342348231744154155832348315212410522639989775364609883384968859163214576473552198807914180585659679878787145983981626501291749394363082135783899081477324)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62420940194195059990493449231064818103452028679694449915721364572487033290760 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12178
  rw [show get s16 12178 = 62420940194195059990493449231064818103452028679694449915721364572487033290760 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62420940194195059990493449231064818103452028679694449915721364572487033290760)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b96 : f 96 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = false)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62420940194195059990493449231064818103452028679694449915721364572487033290760 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62420940194195059990493449231064818103452028679694449915721364572487033290760 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=183 ∨ z.val=192 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b39,b48,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b91,b96,b112,b113,b120,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b80 : total t p u 80 = true := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact eq.mpr (j14.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b96 : total t p u 96 = false := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j15.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = false := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b39 b48 b49 b56 b60 b61 b62 b65 b76 b77 b80 b86 b91 b96 b112 b113 b120 b124 b125 b127
