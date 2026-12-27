import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018749874179) (leaf 72020360486915)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 37933755179011)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 4374789))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (.fork (leaf 40133852209159) (leaf 40133852209157))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933166587913) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 43432789794823))) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 668530539777937239348428750854))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4309263)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 64327134912533) (.fork (leaf 4243733) (leaf 4342037)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210967) (leaf 4325655)) (.fork (leaf 18143619768341) (.fork (leaf 18143619768329) (leaf 693292364427837485998026162184)))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 35737953378329))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214231765019))) (.fork (leaf 85218258296859) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 51129505521691)))) (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (.fork (leaf 4325661) (leaf 18144022454287))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34636696870927) (leaf 708149458509379421723259224078)) (.fork (leaf 4260127) (.fork (leaf 35736342749209) (leaf 53328528793625)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 53328528777241) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 70925010083873) (leaf 54428443107331))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428711542787) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4358439)) (.fork (leaf 4374823) (.fork (leaf 32438747504683) (leaf 58827026571307))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4358443)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 62125695688749) (leaf 62126769446957))) (.fork (leaf 752720740753933180650568089616) (.fork (leaf 4358449) (leaf 32439284441139))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 23 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 63225610018867) (leaf 98410250559539)) (.fork (leaf 98414008655923) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)))) (.fork (.fork (leaf 4276531) (.fork (leaf 33538661834773) (leaf 29140480991253))) (.fork (leaf 64324987412501) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 10] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)))) (.fork (.fork (leaf 66528305684533) (.fork (leaf 4243765) (leaf 4358453))) (.fork (leaf 4374837) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 35738356228151) (leaf 66528439902263)))) (.fork (.fork (leaf 69826974834743) (leaf 4210999)) (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 31339772813337))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 31, 59, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (leaf 772530199529286403885239795752) (.fork (leaf 4276537) (leaf 34638576050203))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 60, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 69823216705591) (leaf 69823216672815))) (.fork (leaf 69823216672799) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55530236715013) (leaf 46734412128261)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 4243781) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47834057990151) (.fork (leaf 44535523123271) (leaf 57730333745223))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535120437257) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))) (.fork (leaf 66527500640329) (.fork (leaf 4227401) (leaf 4260169))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923)))) (.fork (.fork (leaf 58829174317131) (leaf 817101480593356629586108497930)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309323) (leaf 4342091)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 6] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4342093)))) (.fork (.fork (leaf 52232104534087) (leaf 61029271330891)) (.fork (leaf 61029271330887) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)))) (.fork (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4309327) (.fork (leaf 4342095) (leaf 4391247))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 62128917192783)))) (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 836910939368709853920291733522))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 51132995510293) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 4243797))) (.fork (leaf 4325717) (.fork (leaf 4391253) (leaf 52232641372183))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 48934106603545) (leaf 53332287348809)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 53332287332425))) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 52233044189211) (leaf 51133398278171))) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 67626072694811))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 68725718605901)))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718491165)) (.fork (leaf 861672762837914890463374573596) (.fork (leaf 70926889394269) (leaf 4243805)))) (.fork (.fork (leaf 4342109) (.fork (leaf 53332690034775) (leaf 53332690034767))) (.fork (leaf 69825498701915) (.fork (leaf 53332690001999) (leaf 69825498701911))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 69825364418639) (leaf 70927023611999)))) (.fork (.fork (leaf 53332690051105) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))) (.fork (leaf 4391265) (.fork (leaf 124801482793059) (leaf 124802288115811))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124801482776611) (leaf 124801751212067)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 17, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61029808365639) (leaf 886434585716887172541300916262)) (.fork (leaf 4391271) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 66527500755017) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 891386950410734484999266664488) (leaf 70926621089897)) (.fork (leaf 4276585) (.fork (leaf 4358505) (leaf 61030076801067)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 68726792478765))) (.fork (leaf 59930564993069) (.fork (leaf 62129722662957) (leaf 68727060930605))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 62129856929871)))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826438324303) (leaf 69826438324271)) (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 64329148555347))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64329148555315) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 68727597867123) (leaf 66528306159669)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 921101138278638931019851006004) (leaf 921101138131064978430174593076)) (.fork (leaf 921101138278652443468940214356) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4325749) (leaf 4358517)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377399) (leaf 69827109511223))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975260727) (.fork (leaf 69826975162423) (leaf 69826975031351)))) (.fork (.fork (leaf 70927023808631) (.fork (leaf 66528306077785) (leaf 66528306077753))) (.fork (leaf 70926621024345) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 137997098901611))) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 69827243696219))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (.fork (leaf 68727329366109) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [58, 54, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 4391293)))) (.fork (.fork (leaf 70927023825015) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527)))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590881) (leaf 70926889590849)))) (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (leaf 70926621089889) (.fork (leaf 70926620958785) (leaf 70926084087873))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 74225961426947) (leaf 80823165411331)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989))) (.fork (leaf 4538757) (.fork (leaf 78624276406403) (leaf 91818415939715))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91818818592899) (leaf 91819355463811)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4473223)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 92918464454789) (leaf 110512261177481))) (.fork (leaf 128106594902153) (.fork (leaf 85221614641283) (leaf 85221748859011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 4407695))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456847) (leaf 88520417976457)) (.fork (leaf 114908697043081) (.fork (leaf 114909770817677) (leaf 114909770817673)))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116008879808643) (leaf 117110136283269)) (.fork (leaf 1000319631452557349114944307220) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)))) (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 102814874558491) (.fork (leaf 120407060602907) (leaf 120409073868827))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (leaf 121506840682651) (.fork (leaf 121506572230805) (leaf 88521357615247))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105014166282395) (leaf 105014032031887)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 127004935774343)))) (.fork (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 128104447385737) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4555179) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (leaf 95119232573485) (.fork (leaf 97318390243373) (leaf 103915728511021))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 131403384971431)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 131404458746023))) (.fork (leaf 105015105871919) (.fork (leaf 131403384938639) (leaf 131404458745999))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371365736244199323451438) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 4407727) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004))) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4555189) (leaf 106115288703145)))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (.fork (leaf 1089462195056333739223231430712) (leaf 4473273))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015911276699) (leaf 105015911211163)) (.fork (leaf 138001528610971) (.fork (leaf 102816351084699) (leaf 138001260044443)))) (.fork (.fork (leaf 139100906021037) (.fork (leaf 106115557138605) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 139100905906333))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4555199) (leaf 4571583)) (.fork (leaf 106115691389089) (.fork (leaf 106115557171361) (leaf 141300197695649))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124808194449539) (leaf 117111747322053)))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [106, 114, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4506053)))) (.fork (.fork (leaf 119310502109321) (.fork (leaf 120410416455883) (leaf 1134023806189564056888371396682))) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4440523))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538827) (leaf 114912724082885)) (.fork (leaf 114912724033677) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506061) (leaf 4587981)) (.fork (leaf 122609573945543) (.fork (leaf 131405532717199) (leaf 132507191877839)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 114912724066449) (leaf 132505178579089))) (.fork (leaf 132505178546321) (.fork (leaf 1148880900271092483464258715728) (leaf 4456913))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 120410953392339) (leaf 119311441764563)) (.fork (leaf 121510599237781) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538837) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)))) (.fork (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 136905775325399) (leaf 4407767))) (.fork (leaf 136903762043093) (.fork (leaf 121510733373595) (leaf 138003542139035))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 121510733455565) (.fork (leaf 139103053766869) (leaf 139103053766861)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 1178586625400023222798062420060) (.fork (leaf 4440541) (leaf 4563499))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 129208120270947) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128108474425541) (leaf 1198399711211152762293703704676)) (.fork (leaf 4424165) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 132506789404841))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904835915945) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 1208304440598833875863278780520) (leaf 141303956250857))) (.fork (leaf 4473321) (.fork (leaf 138004750229731) (leaf 131407411962059))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (.fork (leaf 132507057873069) (leaf 139104127639725)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 139104127393965))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058031)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138005152948451) (leaf 134706483716275)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 139104933028083)))) (.fork (.fork (leaf 136905641320661) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 4440565) (leaf 136905775538391))) (.fork (leaf 136905775440087) (.fork (leaf 1242968575345848894931856703606) (leaf 4407799))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303956300021) (leaf 141303956300009)) (.fork (leaf 141303956283609) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229307) (leaf 139105067163867)))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224719069) (leaf 1257824460501553204927940493436))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751809))) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 1267728283084220674326203465856))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1267728283084220674327277469824) (leaf 4456961)) (.fork (leaf 4489729) (.fork (leaf 4555265) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1138699) (.fork (leaf 1155085) (leaf 1171471))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 4 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))) (.fork (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875))) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069)))) (.fork (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1925227))) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473)))) (.fork (.fork (leaf 138000454344751) (.fork (leaf 138000856997941) (leaf 138003004481621))) (.fork (leaf 138003138699351) (.fork (leaf 1204235) (leaf 1335307))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 16 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138723) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 12885426187)))) (.fork (.fork (leaf 12886040640) (.fork (leaf 1597451) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14362001419))))) :=
  ⟨⟨⟨(jointC h 4 1 16 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 31 0 (by decide)),⟨(jointC h 4 0 32 1 (by decide)),(jointC h 4 0 37 0 (by decide))⟩⟩,⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080799796))))) :=
  ⟨⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 16 1 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13691412556)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696))) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 11677319203))))) :=
  ⟨⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 0 (by decide)),⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩,⟨(jointC h 8 1 59 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1597475) (.fork (leaf 13690830883) (leaf 13691543628))))) :=
  ⟨⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 32 1 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14227767331) (leaf 14362001443)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166))))) :=
  ⟨⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 42 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 131953073193006)))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 112162266251316))))) :=
  ⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 12214362166)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 131953610063926))) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 12885450816))))) :=
  ⟨⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 37 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩,⟨(jointC h 26 0 59 0 (by decide)),⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087801408) (leaf 112163071557696)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576)))) (.fork (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))))) :=
  ⟨⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 37 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 59 0 (by decide)),⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩,⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603)))) (.fork (.fork (leaf 16913031292) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (leaf 131955086458956) (.fork (leaf 136353133035596) (leaf 138552156323916))))) :=
  ⟨⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 32 0 59 0 (by decide)),⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩,⟨(jointC h 37 0 55 0 (by decide)),⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 131955757547606) (leaf 138552827412566)))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (.fork (leaf 2301963) (leaf 2302091))))) :=
  ⟨⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩,⟨(jointC h 59 0 61 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 1 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947)))) (.fork (.fork (leaf 2744331) (.fork (leaf 2891787) (leaf 2891915))) (.fork (leaf 3022859) (.fork (leaf 3088395) (leaf 3137675))))) :=
  ⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 38 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3580043)))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3842059))))) :=
  ⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4136971) (.fork (leaf 4137099) (leaf 4169739)))) (.fork (.fork (leaf 2302099) (.fork (leaf 2482323) (leaf 2531475))) (.fork (leaf 2547859) (.fork (leaf 2629779) (leaf 2695315))))) :=
  ⟨⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 0 59 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 11 0 (by decide)),⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩,⟨(endpointC h 8 1 26 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2728083) (leaf 2744467)) (.fork (leaf 2891923) (.fork (leaf 3022995) (leaf 3088531)))) (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3678355))))) :=
  ⟨⟨⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 38 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776659) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 4071571) (leaf 4137107)))) (.fork (.fork (leaf 4169875) (.fork (leaf 2301987) (leaf 2629667))) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331))))) :=
  ⟨⟨⟨(endpointC h 8 1 37 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 61 1 (by decide)),⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨(endpointC h 16 1 31 0 (by decide)),⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2727971) (leaf 2744355)) (.fork (leaf 2891811) (.fork (leaf 2891939) (leaf 3022883)))) (.fork (.fork (leaf 3088419) (.fork (leaf 3285027) (leaf 3285155))) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3514531))))) :=
  ⟨⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 38 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 1 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩,⟨(endpointC h 16 0 19 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4136995))) (.fork (leaf 4169763) (.fork (leaf 21543370798) (leaf 22080241710))))) :=
  ⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩⟩,⟨(endpointC h 16 0 61 1 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 28522692654)))) (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 34159837230))))) :=
  ⟨⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25301516340)))) (.fork (.fork (leaf 25704169524) (.fork (leaf 26912129076) (leaf 28522741812))) (.fork (leaf 30133354548) (.fork (leaf 30938660916) (leaf 33354580020))))) :=
  ⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 62 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩,⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 25301532726)))) (.fork (.fork (leaf 26912145462) (leaf 28522758198)) (.fork (leaf 30133370934) (.fork (leaf 30938677302) (leaf 33354596406))))) :=
  ⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34159902774) (leaf 17516986432)) (.fork (leaf 18859163712) (.fork (leaf 20201340992) (leaf 20335558720)))) (.fork (.fork (leaf 20738211904) (.fork (leaf 20872429632) (leaf 21543518272))) (.fork (leaf 22080389184) (.fork (leaf 22348824640) (leaf 22483042368))))) :=
  ⟨⟨⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩,⟨(endpointC h 31 0 11 0 (by decide)),⟨(endpointC h 31 0 21 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 25 0 (by decide)),⟨(endpointC h 31 0 26 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩,⟨(endpointC h 31 0 35 0 (by decide)),⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23019913280) (leaf 23691001920)) (.fork (leaf 24764743744) (.fork (leaf 25301614656) (leaf 25704267840)))) (.fork (.fork (leaf 26912227392) (leaf 28522840128)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30133452864))))) :=
  ⟨⟨⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938759232) (leaf 31475630144)) (.fork (leaf 32549371968) (.fork (leaf 33354678336) (leaf 33891549248)))) (.fork (.fork (leaf 34159984704) (.fork (leaf 2302147) (leaf 2629699))) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363))))) :=
  ⟨⟨⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩,⟨(endpointC h 31 0 49 1 (by decide)),⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 61 1 (by decide)),⟨(endpointC h 32 1 11 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 2891971) (leaf 3022915)))) (.fork (.fork (leaf 3088451) (.fork (leaf 3137731) (leaf 3285059))) (.fork (leaf 3285187) (.fork (leaf 3481795) (leaf 3580099))))) :=
  ⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 1 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 1 62 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 4169795))) (.fork (leaf 18859262028) (.fork (leaf 20738310220) (leaf 22080487500))))) :=
  ⟨⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩⟩,⟨(endpointC h 37 0 11 0 (by decide)),⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23020011596) (leaf 23691100236)) (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25704366156)))) (.fork (.fork (leaf 28522938444) (leaf 29328244812)) (.fork (leaf 30133551180) (.fork (leaf 31475728460) (leaf 33354776652))))) :=
  ⟨⟨⟨(endpointC h 37 0 42 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩,⟨(endpointC h 37 0 55 0 (by decide)),⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),⟨(endpointC h 37 0 41 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18859327572) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (leaf 23691165780) (.fork (leaf 26912391252) (leaf 28523003988))) (.fork (leaf 29328310356) (.fork (leaf 30133616724) (leaf 30938923092))))) :=
  ⟨⟨⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩,⟨(endpointC h 41 0 11 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 47 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩,⟨(endpointC h 41 0 25 1 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354842196) (leaf 34160148564)) (.fork (leaf 18859343958) (.fork (leaf 21543698518) (leaf 23691182166)))) (.fork (.fork (leaf 29328326742) (leaf 30938939478)) (.fork (leaf 17517379696) (.fork (leaf 18859556976) (leaf 20738605168))))) :=
  ⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩,⟨(endpointC h 42 0 11 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 25 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 1 0 (by decide)),⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20872822896) (leaf 21543911536)) (.fork (leaf 22080782448) (.fork (leaf 22483435632) (leaf 22886088816)))) (.fork (.fork (leaf 23020306544) (.fork (leaf 23691395184) (leaf 25302007920))) (.fork (leaf 25704661104) (.fork (leaf 26912620656) (leaf 28523233392))))) :=
  ⟨⟨⟨(endpointC h 55 0 26 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 35 0 (by decide)),⟨(endpointC h 55 0 38 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 42 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩,⟨(endpointC h 55 0 62 0 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28791668848) (leaf 30133846128)) (.fork (leaf 30939152496) (.fork (leaf 31476023408) (leaf 33355071600)))) (.fork (.fork (leaf 33891942512) (leaf 34160377968)) (.fork (leaf 17517445240) (.fork (leaf 18859622520) (leaf 20872888440))))) :=
  ⟨⟨⟨(endpointC h 55 0 21 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩,⟨(endpointC h 59 0 1 0 (by decide)),⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 22483501176) (.fork (leaf 23691460728) (leaf 24765202552)))) (.fork (.fork (leaf 26912686200) (.fork (leaf 28523298936) (leaf 29328605304))) (.fork (leaf 30133911672) (.fork (leaf 30939218040) (leaf 33355137144))))) :=
  ⟨⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩,⟨(endpointC h 59 0 38 0 (by decide)),⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 7 1 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩⟩,⟨(endpointC h 59 0 31 1 (by decide)),⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160443512) (leaf 17517478012)) (.fork (leaf 18859655292) (.fork (leaf 19128090748) (leaf 20336050300)))) (.fork (.fork (leaf 20738703484) (.fork (leaf 20872921212) (leaf 21544009852))) (.fork (leaf 22080880764) (.fork (leaf 22349316220) (leaf 22483533948))))) :=
  ⟨⟨⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 1 0 (by decide))⟩,⟨(endpointC h 61 0 11 0 (by decide)),⟨(endpointC h 61 0 13 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 25 0 (by decide)),⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩,⟨(endpointC h 61 0 35 0 (by decide)),⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23020404860) (leaf 23691493500)) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 26912718972)))) (.fork (.fork (leaf 28523331708) (.fork (leaf 29328638076) (leaf 30133944444))) (.fork (leaf 30939250812) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩,⟨(endpointC h 61 0 55 0 (by decide)),⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩,⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018749874179) (leaf 72020360486915)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 37933755179011)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 4374789)))))) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (.fork (leaf 40133852209159) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 48933166587913) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 43432789794823))) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 668530539777937239348428750854))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4309263)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 64327134912533) (.fork (leaf 4243733) (leaf 4342037)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4325655)) (.fork (leaf 18143619768341) (.fork (leaf 18143619768329) (leaf 693292364427837485998026162184)))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 35737953378329))))) (.fork (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214231765019))) (.fork (leaf 85218258296859) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 51129505521691)))) (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (.fork (leaf 4325661) (leaf 18144022454287))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 708149458509379421723259224078)) (.fork (leaf 4260127) (.fork (leaf 35736342749209) (leaf 53328528793625)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 53328528777241) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 70925010083873) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4358439)) (.fork (leaf 4374823) (.fork (leaf 32438747504683) (leaf 58827026571307))))) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4358443)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 62125695688749) (leaf 62126769446957))) (.fork (leaf 752720740753933180650568089616) (.fork (leaf 4358449) (leaf 32439284441139)))))) (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 98410250559539)) (.fork (leaf 98414008655923) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)))) (.fork (.fork (leaf 4276531) (.fork (leaf 33538661834773) (leaf 29140480991253))) (.fork (leaf 64324987412501) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))))) (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)))) (.fork (.fork (leaf 66528305684533) (.fork (leaf 4243765) (leaf 4358453))) (.fork (leaf 4374837) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 35738356228151) (leaf 66528439902263)))) (.fork (.fork (leaf 69826974834743) (leaf 4210999)) (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 31339772813337))))) (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (leaf 772530199529286403885239795752) (.fork (leaf 4276537) (leaf 34638576050203)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 69823216705591) (leaf 69823216672815))) (.fork (leaf 69823216672799) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))))) (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 46734412128261)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 4243781) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47834057990151) (.fork (leaf 44535523123271) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 44535120437257) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))) (.fork (leaf 66527500640329) (.fork (leaf 4227401) (leaf 4260169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923)))) (.fork (.fork (leaf 58829174317131) (leaf 817101480593356629586108497930)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (leaf 4342091)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))))) (.fork (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4342093)))) (.fork (.fork (leaf 52232104534087) (leaf 61029271330891)) (.fork (leaf 61029271330887) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)))) (.fork (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4309327) (.fork (leaf 4342095) (leaf 4391247))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 62128917192783)))) (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 51132995510293) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863303177095435342177665044) (leaf 4243797))) (.fork (leaf 4325717) (.fork (leaf 4391253) (leaf 52232641372183)))))) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 48934106603545) (leaf 53332287348809)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 53332287332425))) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 52233044189211) (leaf 51133398278171))) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 67626072694811)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 68725718605901)))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718491165)) (.fork (leaf 861672762837914890463374573596) (.fork (leaf 70926889394269) (leaf 4243805)))) (.fork (.fork (leaf 4342109) (.fork (leaf 53332690034775) (leaf 53332690034767))) (.fork (leaf 69825498701915) (.fork (leaf 53332690001999) (leaf 69825498701911)))))) (.fork (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 69825364418639) (leaf 70927023611999)))) (.fork (.fork (leaf 53332690051105) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))) (.fork (leaf 4391265) (.fork (leaf 124801482793059) (leaf 124802288115811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801482776611) (leaf 124801751212067)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 886434585716887172541300916262)) (.fork (leaf 4391271) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 66527500755017) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 891386950410734484999266664488) (leaf 70926621089897)) (.fork (leaf 4276585) (.fork (leaf 4358505) (leaf 61030076801067)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 68726792478765))) (.fork (leaf 59930564993069) (.fork (leaf 62129722662957) (leaf 68727060930605)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 62129856929871)))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 69826438324303) (leaf 69826438324271)) (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 64329148555347))))) (.fork (.fork (.fork (leaf 64329148555315) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 68727597867123) (leaf 66528306159669)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 921101138278638931019851006004) (leaf 921101138131064978430174593076)) (.fork (leaf 921101138278652443468940214356) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4325749) (leaf 4358517)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377399) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975260727) (.fork (leaf 69826975162423) (leaf 69826975031351)))) (.fork (.fork (leaf 70927023808631) (.fork (leaf 66528306077785) (leaf 66528306077753))) (.fork (leaf 70926621024345) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289))))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 137997098901611))) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 69827243696219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (.fork (leaf 68727329366109) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 4391293)))) (.fork (.fork (leaf 70927023825015) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69826975096895) (leaf 945862961526514563876414799934)))))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527)))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590881) (leaf 70926889590849)))) (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (leaf 70926621089889) (.fork (leaf 70926620958785) (leaf 70926084087873))))))) (.fork (.fork (.fork (.fork (.fork (leaf 74225961426947) (leaf 80823165411331)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989))) (.fork (leaf 4538757) (.fork (leaf 78624276406403) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 91819355463811)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4473223)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 92918464454789) (leaf 110512261177481))) (.fork (leaf 128106594902153) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 4407695)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 88520417976457)) (.fork (leaf 114908697043081) (.fork (leaf 114909770817677) (leaf 114909770817673)))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))))) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 117110136283269)) (.fork (leaf 1000319631452557349114944307220) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)))) (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 102814874558491) (.fork (leaf 120407060602907) (leaf 120409073868827))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (leaf 121506840682651) (.fork (leaf 121506572230805) (leaf 88521357615247))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 105014032031887)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 127004935774343)))) (.fork (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 128104447385737) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4555179) (.fork (leaf 97318390292525) (leaf 95119232770093))) (.fork (leaf 95119232573485) (.fork (leaf 97318390243373) (leaf 103915728511021))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 131403384971431)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 131404458746023))) (.fork (leaf 105015105871919) (.fork (leaf 131403384938639) (leaf 131404458745999)))))) (.fork (.fork (.fork (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371365736244199323451438) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 4407727) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004))) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4555189) (leaf 106115288703145)))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (.fork (leaf 1089462195056333739223231430712) (leaf 4473273))))) (.fork (.fork (.fork (leaf 105015911276699) (leaf 105015911211163)) (.fork (leaf 138001528610971) (.fork (leaf 102816351084699) (leaf 138001260044443)))) (.fork (.fork (leaf 139100906021037) (.fork (leaf 106115557138605) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 139100905906333)))))) (.fork (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4555199) (leaf 4571583)) (.fork (leaf 106115691389089) (.fork (leaf 106115557171361) (leaf 141300197695649))))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124808194449539) (leaf 117111747322053)))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020))))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4506053)))) (.fork (.fork (leaf 119310502109321) (.fork (leaf 120410416455883) (leaf 1134023806189564056888371396682))) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4440523)))))) (.fork (.fork (.fork (.fork (leaf 4538827) (leaf 114912724082885)) (.fork (leaf 114912724033677) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))) (.fork (.fork (.fork (leaf 4506061) (leaf 4587981)) (.fork (leaf 122609573945543) (.fork (leaf 131405532717199) (leaf 132507191877839)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 114912724066449) (leaf 132505178579089))) (.fork (leaf 132505178546321) (.fork (leaf 1148880900271092483464258715728) (leaf 4456913))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120410953392339) (leaf 119311441764563)) (.fork (leaf 121510599237781) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669))))) (.fork (.fork (.fork (leaf 4538837) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)))) (.fork (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 136905775325399) (leaf 4407767))) (.fork (leaf 136903762043093) (.fork (leaf 121510733373595) (leaf 138003542139035)))))) (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 121510733455565) (.fork (leaf 139103053766869) (leaf 139103053766861)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 1178586625400023222798062420060) (.fork (leaf 4440541) (leaf 4563499))))) (.fork (.fork (.fork (leaf 129208120270947) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 1198399711211152762293703704676)) (.fork (leaf 4424165) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 1208304440598833875863278780520) (leaf 141303956250857))) (.fork (leaf 4473321) (.fork (leaf 138004750229731) (leaf 131407411962059)))))) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 129207851638955) (.fork (leaf 132507057873069) (leaf 139104127639725)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058031)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 134706483716275)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 139104933028083)))) (.fork (.fork (leaf 136905641320661) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))))) (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 4440565) (leaf 136905775538391))) (.fork (leaf 136905775440087) (.fork (leaf 1242968575345848894931856703606) (leaf 4407799))))) (.fork (.fork (.fork (leaf 141303956300021) (leaf 141303956300009)) (.fork (leaf 141303956283609) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229307) (leaf 139105067163867)))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224719069) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751809))) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 1267728283084220674326203465856)))))) (.fork (.fork (.fork (.fork (leaf 1267728283084220674327277469824) (leaf 4456961)) (.fork (leaf 4489729) (.fork (leaf 4555265) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1138699) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))) (.fork (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875))) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069)))) (.fork (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1925227))) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473)))) (.fork (.fork (leaf 138000454344751) (.fork (leaf 138000856997941) (leaf 138003004481621))) (.fork (leaf 138003138699351) (.fork (leaf 1204235) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 12885426187)))) (.fork (.fork (leaf 12886040640) (.fork (leaf 1597451) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14362001419)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13691412556)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696))) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 11677319203)))))) (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1597475) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 14362001443)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 131953073193006)))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 112162266251316))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 12214362166)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 131953610063926))) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 12885450816)))))) (.fork (.fork (.fork (.fork (leaf 13087801408) (leaf 112163071557696)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576)))) (.fork (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603)))) (.fork (.fork (leaf 16913031292) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (leaf 131955086458956) (.fork (leaf 136353133035596) (leaf 138552156323916)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 131955757547606) (leaf 138552827412566)))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (.fork (leaf 2301963) (leaf 2302091))))) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947)))) (.fork (.fork (leaf 2744331) (.fork (leaf 2891787) (leaf 2891915))) (.fork (leaf 3022859) (.fork (leaf 3088395) (leaf 3137675)))))) (.fork (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3580043)))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3842059))))) (.fork (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4136971) (.fork (leaf 4137099) (leaf 4169739)))) (.fork (.fork (leaf 2302099) (.fork (leaf 2482323) (leaf 2531475))) (.fork (leaf 2547859) (.fork (leaf 2629779) (leaf 2695315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2728083) (leaf 2744467)) (.fork (leaf 2891923) (.fork (leaf 3022995) (leaf 3088531)))) (.fork (.fork (leaf 3121299) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3678355))))) (.fork (.fork (.fork (leaf 3776659) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 4071571) (leaf 4137107)))) (.fork (.fork (leaf 4169875) (.fork (leaf 2301987) (leaf 2629667))) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331)))))) (.fork (.fork (.fork (.fork (leaf 2727971) (leaf 2744355)) (.fork (leaf 2891811) (.fork (leaf 2891939) (leaf 3022883)))) (.fork (.fork (leaf 3088419) (.fork (leaf 3285027) (leaf 3285155))) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3514531))))) (.fork (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4136995))) (.fork (leaf 4169763) (.fork (leaf 21543370798) (leaf 22080241710))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 25301467182) (.fork (leaf 26912079918) (leaf 28522692654)))) (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 34159837230))))) (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25301516340)))) (.fork (.fork (leaf 25704169524) (.fork (leaf 26912129076) (leaf 28522741812))) (.fork (leaf 30133354548) (.fork (leaf 30938660916) (leaf 33354580020)))))) (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 25301532726)))) (.fork (.fork (leaf 26912145462) (leaf 28522758198)) (.fork (leaf 30133370934) (.fork (leaf 30938677302) (leaf 33354596406))))) (.fork (.fork (.fork (leaf 34159902774) (leaf 17516986432)) (.fork (leaf 18859163712) (.fork (leaf 20201340992) (leaf 20335558720)))) (.fork (.fork (leaf 20738211904) (.fork (leaf 20872429632) (leaf 21543518272))) (.fork (leaf 22080389184) (.fork (leaf 22348824640) (leaf 22483042368))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23019913280) (leaf 23691001920)) (.fork (leaf 24764743744) (.fork (leaf 25301614656) (leaf 25704267840)))) (.fork (.fork (leaf 26912227392) (leaf 28522840128)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30133452864))))) (.fork (.fork (.fork (leaf 30938759232) (leaf 31475630144)) (.fork (leaf 32549371968) (.fork (leaf 33354678336) (leaf 33891549248)))) (.fork (.fork (leaf 34159984704) (.fork (leaf 2302147) (leaf 2629699))) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363)))))) (.fork (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 2891971) (leaf 3022915)))) (.fork (.fork (leaf 3088451) (.fork (leaf 3137731) (leaf 3285059))) (.fork (leaf 3285187) (.fork (leaf 3481795) (leaf 3580099))))) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (.fork (leaf 4137155) (leaf 4169795))) (.fork (leaf 18859262028) (.fork (leaf 20738310220) (leaf 22080487500)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23020011596) (leaf 23691100236)) (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25704366156)))) (.fork (.fork (leaf 28522938444) (leaf 29328244812)) (.fork (leaf 30133551180) (.fork (leaf 31475728460) (leaf 33354776652))))) (.fork (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18859327572) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (leaf 23691165780) (.fork (leaf 26912391252) (leaf 28523003988))) (.fork (leaf 29328310356) (.fork (leaf 30133616724) (leaf 30938923092)))))) (.fork (.fork (.fork (.fork (leaf 33354842196) (leaf 34160148564)) (.fork (leaf 18859343958) (.fork (leaf 21543698518) (leaf 23691182166)))) (.fork (.fork (leaf 29328326742) (leaf 30938939478)) (.fork (leaf 17517379696) (.fork (leaf 18859556976) (leaf 20738605168))))) (.fork (.fork (.fork (leaf 20872822896) (leaf 21543911536)) (.fork (leaf 22080782448) (.fork (leaf 22483435632) (leaf 22886088816)))) (.fork (.fork (leaf 23020306544) (.fork (leaf 23691395184) (leaf 25302007920))) (.fork (leaf 25704661104) (.fork (leaf 26912620656) (leaf 28523233392))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28791668848) (leaf 30133846128)) (.fork (leaf 30939152496) (.fork (leaf 31476023408) (leaf 33355071600)))) (.fork (.fork (leaf 33891942512) (leaf 34160377968)) (.fork (leaf 17517445240) (.fork (leaf 18859622520) (leaf 20872888440))))) (.fork (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 22483501176) (.fork (leaf 23691460728) (leaf 24765202552)))) (.fork (.fork (leaf 26912686200) (.fork (leaf 28523298936) (leaf 29328605304))) (.fork (leaf 30133911672) (.fork (leaf 30939218040) (leaf 33355137144)))))) (.fork (.fork (.fork (.fork (leaf 34160443512) (leaf 17517478012)) (.fork (leaf 18859655292) (.fork (leaf 19128090748) (leaf 20336050300)))) (.fork (.fork (leaf 20738703484) (.fork (leaf 20872921212) (leaf 21544009852))) (.fork (leaf 22080880764) (.fork (leaf 22349316220) (leaf 22483533948))))) (.fork (.fork (.fork (leaf 23020404860) (leaf 23691493500)) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 26912718972)))) (.fork (.fork (leaf 28523331708) (.fork (leaf 29328638076) (leaf 30133944444))) (.fork (leaf 30939250812) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [37193103907136902041601,43893531317140859200334999466348547,26861107753999117488134,2416720113589386319141960028201,244597423605448176702958263867608043563,3141202418515732948872923307636965035434883125192414345319394166214739,249914984625695158228834904699001540693,26861107767210439053399,26611551472501694385986224773140627,20771693305280312827445610525757589,1911588589766211018007340781731,2535586541190792238241093783716,170826244593452073187050580340874055850,186104251986539797038821883895200616637,43974660955555465882030788471492846,4476666847251496850742612988151,37970849813664040400864413412364567,204715715923834479875035254791665914148,26611551468874179003327384360587587,1022704966094689711001875030001401226245167386573181564172735470077077412485431601059313324359,22717804197570936019325552790081865,2795589178279578608743152335584827031729545696354209435981,43567507215594198805125342282715471,252573765135816230549585931142220648788,227315350190570389196951895310477332821,42512821916204311943080085215842646,249914985784408244811304208980258820440,30830520495764038548345119040770397,252573765106100831984798803976665862496,2466242550864079988654623822211,16227383606804815303860664960029080,51427706686324176493350459983119993995390011595059018532164025,206050380169896251046883095051997319611,252573765106091158954712165305969709546,128285836808391485542111762608154907118,24502874215652749248897149037777391,70000401192138630188740167631716402754776559910798564450767608031902252146857775650712706554141970942,35420397004213234995711]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9200383002772670099885363447082693415080804941359987646742457085917207191705920612151085657452865281086604887365695119280442588698128583587093857629997794193803969587485167973270138710204169608641492811109932358017816212367354067163113623821375335400846223741329704139824574776118195775159619320288241954380196972046589439255762834007903383101417973418142152710088882727507421088213925136027254249868730650854355338789599087521211467982755913888774486842607426890239229668807215236883161532368974381365914015415984601859926654938422303449790962027570744209450409821258382828048823763576700717702371032365769885540970743006858975448917820469091689976000567145709692591870996535486690580242796968368151895059889683457695893052080833790522335545249431878875611109320817647688456431263671627184973869032620190543200650454677252496962813926614257243464505113289142607153333188921864683502826506984337676509690973209203822466272847402201521077894165840446575013288059053467257955305194104411941187056634608453262657482484621305535791161009116590921074216558268771305248676705346087098321161087456975139001907183621053102380227182663657640812938766369432442263931022206573121412358004690181215628677510920369322142032560594535893919334730928914145174902177687681857353464349698372611439050032349621720344863151758255899387824737089904458572658765753596639301459673777776183904961234844643109628299572343751250012572515766894216549432745721843520075277216376027174433247159333315487695031550461819452332977415842706550545953453091729988268589101568263788325577498389448759592783375709733478118629106483197411136349421182959566995295888415551298502474372370766581163956120963221717026284558573238405376110357800307192047557504875367504889295347977329840674304598837162118340013325319120550495404048963237397586886556927283771209186820156211187800011670997508403619497184058586789308664641510523000411968727678425292845159736791139772367323157893791498626109360162985023378806033627560391291196641845787643603069994593752103298858755310697830593035503801944632595740219955434521762139123654314059701784086754968536020250720038047174082511255295910849280207832438206944504017146270066095380618399976478442345632979898042941235634203157671965651366928357641229480046893207907955438839791865203168840227438313425657510817576077478267865986216594411438630572846087802706506332997441457499322864700075138269959241067416966807208358921455377718043015543244280570557094602398108193216922578058481561252832868357693296981522280612032616040875126951117513036884497531064884368202181686934704725469805363563608905247971949158988170439721457796157752215937541728471334523037571274476308992852911381335565444053906414993607706330405850312708353400270664082661187083631602339514027479538694632296129324061145180065822409861174013818404236112204171970969974082501368587760631881144075423478349926726167569523309755730261403342054292020004398)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [310731275328067082968666626,3763488851832612090560235606564,4536095224758256227553485591125,32886730854116157514563312765433374896712696566422,36348583891762914624401709066097496,29856974738307891843248747082847174,249914984625687904231195323970551976903,25151990491887668129870123727786953,329669314529127012267222960764056245194,30830520495764038638417111588180941,562238001002685586946655315012484748914853222832333354085378866764097977687078127426430534941733231367118,51427804789987323114912805859348814774837757161663851846210531,40161567950068951842328705229722598,343917016506461410745986964271509832581139837535460774518666811060941147327493918590250914491249355353040813384800801555445748735]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1440183609486184784963786401887680346837411007442886891455731741227471324735918771740368372629459018753694214930829537921283836360052338290114698137468609935933907271775866630073786180006316719572035493211354039744303181246900685700056482046788382872335344647986106852230712368592799396682357374025649407923183062353871500831949155289898279484726279238443803566047482641364788898792001410002596466509801971268444717231184530220416874464690055861213452121319745246837793177867735300632798295183406672544670733748948542948736696346120489564187370412855480184933082053992844511358727409186964051614722980694170332482243541024977825608497506850900224835961395295314464712970355035751026523222143168347039461483838087724338427100392815149078573830291954913321488172404255133803370439657388305324325044828267887864714817933826473259814373539449129497223323940641565092118513565266697619841877702597460669859002775458954837388967531773660392667794565949470955385466947209146552675144029451039587622348498510454064597171125041497328151906628908203372521188353766372601753076078166067130409417585933450940950876344725822896405743894801735616327663719177223104610618563989246190844164496272446083030760925082978753266738482357044423534597812063753910691061462064208477063621338571879921118513445780480144320852799213041399908466089584452861872640516222306301622016889895547721912012082957978224489027118788655091792123690762534582288289710338577954372132872566963731782655178958036050233809708324476220297068145181570546531125364977133410192516050949173568053804384722267660433867007513991364071757625833223956485114493291131805637363459168795837018307178808385600156373854776986955881642788430808931475038659234421452793444476798588799668801742021740332166477133879932173691725642851936088627502448405523724683931628556549308821575392064716129370554084195423539920602453687774970213939516796578522526699982145544213096070317366461042020475263851676696740818864085106665691038903764963727424895099208292490669757820852380875581720168492858527246279558474095360351824895591523960721695831375901464711066813323028908228502555783724645073668323619149226490780387466393230331478379014528023689182157365180265331191342510865895548518731224127268230884074390334776110183979965906521898714913682587662171473193357064174755003667128189469793496576720067137830539928862223632422900626159255138745152561821651113757592647812796198142567954950133372603210250443243258060403023717537073178334981093430664522364203097452973249932045958485079956089020910546758374246909142170758721290836546806239836329707207164687588889033669242282559182053447572776077912921146438169501286305020569083761028860258571256961662200059269119915964458731475939459666845483799798151122159719779758577706725300694192417717482085761419021)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [334986226631124635566015799560618382380,22717804196366732980586534314743048,2308629783299049774904388932634775343338763,204715716399240931661029344854877541645,43567269502090665129625028923594000,252573765581478272060221599536183153938,244597423595527730689204753130610758932,233962301535226727747133575536386151702,233962301555033768375663631139632321816,3169205089899514502266808702233,34400878286054996355003299541554460,139864741149,334986226631124635566015735788138665246,140940973343,145237710112,3644650234838908657026756777249,2439314167801031911181859215795346656302372,281815159004971260743622292214492960038,337644439194149424428049649083057313065,3644650234838908665822849799466,41216362200273177183272971102197037,337644682622678749505226878858565653809,24989711405599679413259709092336947,147387618612,42269670743487100654289191162680632,29856974738307892383682901658998073,2951377208353343733151826253114,146314007869,139865003326,136650200384,3347527697054309484932488566083,146311648582,139864216903,142013273416,3644632100508856551023087981899,142011241804,3288099320137791868688260273486,3288099321908733349556975441232,1484759985806680735895459857299617038740705919328589138,3723878398533872701730916635989,30506011848043778176203174583113047,2991094064391856910206391096665,26854801702185222375792807223039323,37929982867170267764064,212692057929625910616795628322530792802,329668097554835392535778668967513036131,233962301564951795799709967101868381541,233962301564954213651349200758264304998,3169281252668872079474821174634,212692057335377215059369014069516309868,3169205088866370713557492831603,209004190203027195483829063202642501465242642108880671530757199227,186104252075671479867369263687937561980,43162096766047774152942870219265405,24989711368122979023220606944548223,186104251986539797038821883895201076608,751328401830199965595201289394025873053751355124290946,244597423605431251298635693903765214595,43242750948432238402841872903017861,253903155380969617994779996593158067593,1807715528375983369304425462182405211592076,40242836255903469238386607995000206,30830530399284353119650688324736399,252567355894381476621443718037472712081,281816538773338266188432059822844941714,4075425880011240044155780317861194941293102519245221354774116303333933160553176750940849421969463063802364212158199338387,4135947361528901964227481495005940680003217291761304313134858782178629434723889213380301064704173879753169080168373917076,3893861435458254283940677186920450898662862272738835409401056762031050307907832180988215826617826160436007711835569624470,204715715329584574506237204186199102873,212690516010896621932307325074059302303,25962722349988821341376621411571106,244597423605431250413191978365706737063,32454242362093741088905258800256426,22717804197572706780649241734026667,1408686131861999970442133991251386387738585117037486032816360954272390095248303578378023175358300780564864257325418527917363003757997,4912455596463784758257670165935,2911758289621937579575088453040,25962682735907564155164629111150002,4437082994599965164110731023797,149533595062,40242806545342526425218438690805175,122047429718497046194311240301905140033911867413948,32453915510860388548481635418871230,42594189297145527381072347183257024,35374632025900666463176820036081090,497488510743559575702609902079183892522248220705111381963418547699897459968641742608872508501863711750736159162078659,4912455596463820795857493038532,329669314529129430118844100839923422662,5618723658711619005937404446344337736594032939042730802737161254095311024176894072713486746191668227527958658739240801735,44542568424457712653901311507502538,200727545010123037155373195676716570059,206045106198739534249954757431967028685,40242836246231324181125711494944207,212692057454248473050364196373801211345,41945152189828673927506035142104530,27099339509208760423651869536490964,372204367044940739490769006057225262551,220668399459952862018772237913366631897,1807715528375983369304425462184607456073179,38133366589275718217158620500137437,220668399459952862018772224714126824927,94535416946567029599937505743076974690160443215285801265582801171425033776843197363252659701857191037737227462086433439231381494265708385760,30830976061325863755319076650915300,3268289863133308068728265840101,30506011848044368562085525836174822,5538028350021403112510656972219243615521229633016817567961203149203415785988867785381310328901663920295586684615092442600,37322020676646714446683558369596906,30830530399284353119650679734310380,233962301564954213651421278145123489262,30506011848043777671793419247850991,233962302485982816232872466982086415856,1916619174420104918231852760711298420086257,3941850149484205748954369037810,4476666848432088471460024292851,253903155380969617994779963607809234420,24502874109260193320881697697502710,233962301564917944991317048545599985144,204715715824799277322554708348766393849,1408686130870345401468669737661189572741677810968864708808459603170449926216405666758751739031254749909586038015398796845774220137981,244597423595537402833757533893366814206,5427072300572356259055441081007446617168070188175916069550188460448953245732309810695123741344242795471120666154747663871]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 126162191010397643375956935884215311883815137630938686300925944700669710541820746823194751029580232945403431163036849314847748328404169343351981159916801967697050629527615861523989422543107660932608372979881030539437239546456977909180343307058601660395142106994623578343005077469756254866841154313431859721521721382899612937870814864693832624879953721498876948872582341021353547546343110431726515940466946327554357678221379193989827300686622023766470436468406599501244579176962419714606560158056960583414641334272730159814988280332672156828327991797308181362221737374767143052292466094430483745279403499491171733602119042477111413149021632541453136918604385950181766653625707992495286939281559332526471371377976398330830728510011323884050423455623346924292936509853187555471484995631793054603814051738760597891082351263135694126332738597614716513887724080332521233416174528305488786294937894012856473871894154478747518589062602361874151349135341205614230435751845896500501841206019922703721632616157976077391256164604596551720664539186872443207575656864154648061125674387123612681785382759400355722167871100233623391850584642234388944860955977775769290108899289299334240233422237260112779412563157290626992292079776973738641029809263090243060852033428962142689607835892172880317414197375824864625815831324301646623565540942080710957584551463509105602418403353582903431633095241888092555704470659294930032362401502583803645649533946017912977282110314093212146718479391354776461006391195316557105782269126728298812502663180945869480385851410377530833774391976896135325094588524185952636030754019652112656060942982145163640751449853965698830376859266794879879200454223058992676172415473110780348872953334232189955079697691065762770643351004691701523844473255537800143906663433964748328620220464430114429952081149433741917687388262738144448366251111443803345753753579686950448894642638347539767135371047054522041726069221463273094262395108467402982484847958875247480984786172071110127472198101822864202907267615763577034393221596315113138330239502723916235171451898516079937950445007267751266727646770592378752376352879670144758602741701879244250250585939174692957662952233077804316078457848293037182230447318206876417632752910581119570812242449802881798941203824671306069501376301238578915417032271076527324453859031141151871387574509910961062603805315277549392013962043635942185400486681212285414654317731396560403868777413849357981289964070447989832385258967765941708348682924325266335458416431281712135669212290540830062146448082355786933703488481984091074239723636672517608299901124319807739075706356129930516175803129886030708204513477617492848022967178932866592438897705344242180498105218405302591669456411104129116040292810830271828790349606134207862118326185272416173765133328447723347070327422905848546169211441889938581735732396997880495630082913276398537022813281555429556785127785028357015359326928425500009272747913624806634287367100459399679124714644327702057498429802837749382127374012167648804105418456669066453615944856430122619837074040925541200439800526581038830561810810702157115285960159554286493659452712167533531686172731649403649969770145361806691048898946667584056283228171660873697007447930044507133036261974141603823111501677149465307854516129928771261911466322680724215783366115505124067663669016808427346665156411634056170150991650851303716206413037449356122392479925356)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [26936099741556029352577140663916034,265862475865002157194043504385235359239,380176407275923842260080016913644009504578146004178440,5497680695676295165803845120866903973106773080948590149979151802229361579146832812110778106472996564299446143513377478160,253903155380969617994779963608614540817,30506011848043778158188776342066708,206045106109543777467506061348937242134,34401264537855543892709526683784729,42837340469862738669863241236420127,43162710791555205890197708333389346,43486615319706200879726026239841828,5568289090780234072552249160726361329045475973721264230408115144009769912561355813526432471601750333127771620872007292457,44461359499843887198057040104986156,45110396607160740651623352146138670,45434994447018386152554990564087345,138791065138,138791327283,138790016565,138790278710,138791982647,138792113720,138792244793,138793686586,41944676733798531495709248820713019,41944914447302065171209562179835452,139867362877,139863955007,139865527872,139865790017,139866052162,139866314307,139867100740,42269195287456958222492404841289285,145237448262,145239021127,145236661832,145238234697,145238627914,145239807563,145240069708,5457333041331187219083909498094149494448426326990904333185245044311520547800841498049133911611659613063214710490944083533,5457333041331187219090471383804356912570371427935633532591172749783413960052819668444689897827994410683260156451303298638,146312173138,146312369747,146312435284,146312959573,146313746006,44218049870799285927118155486926423,140937827929,140938876506,140939400795,140940449372,42593713841115384949275560861865565,142013142622,142013339231,142014453344,42918232394773811676058716882441825,143087670883,143085311588,143086884453,143085180519,143086949992,143087015529,143087081066,143087539819,43242988661935772078342186262140524,144159053421,144159970926,144159512176,144160364145,147385390706,147384997491,147385914996,147384342135,147385521784,147387094649,148457952890,148461098619,148458739324,148459656829,148459918974,5578376004366511059224030709281790676057631286029774185349182201649363405082880929047398537546666073911772671677166622336,44867086978116139380684467528078977,149531694722,149533922947,150607009414,150605436551,150606943880,5659071313056726952650778183406884797130434592055687420125140306541258643270907216379574954836670381144144645801314981513,5659071313056726952657340069117092215252379693000416619531068012013152055522885386775130941053005178764190091761674196618,42269848960903835281478738002482827,42594367514562262008261894023059084,43243404621879115461828206064211597,43567923175537542188611362084787854,164834981778104946304777385899448243855,159518069715737120298897820064782915216,127616597381139409817474135336864093841,167493437809288859307717168816780908178,41945350216704183943947613135672979,42837994143311386508185462827783828,42270086674409139736314939791775381,167495384920639827629739691174061807254,42188976845453308407842385458304663,42269611266746657269405941041075864,127614650230198544068040666104337929881,43163225779453746131677400647472794,43487744333112172858460556668049051,43487764142570948211683791339722396,44217594224227918884573400583509662,44542112777886345611356556604085919,44866631331544772338139712624662176,45191149885203199064922868645238433,44542132587345121000604190248212130,43812342201985809133755960339601059,44461379309302662587322272380753572,44217990394058842542234905365321382,159526507950930367488157768059916392103,43812421488185027889804267282896552,25963197756440607443559670334101162,40242836246231619887554211526121131,26936753373896771997326899487872685,37159692081219635016118158491752110,36672854840490146402280107889759919,5031294213900534324130001360560,30830976061325863755319075576125105,4912451970867007620265117259442,26936753373896771997313700248065715,4555910727129671834804542805684,32291636424574613711617968346076853,3169281252668908119266956416694,3169281252668872081673844430519,4437086614293784211702045218488,4437010451524426632295009490617,4437086614293820249297304688314,30830500683885788332523516058834619,3723878398533908730527935633084,3723878398533872701730916669117,3723878398533908756916214699710,5070913132336882697304813868735,5070913132336882697309109884608,4952064843050818288247934424769,3723869935610413541557664487106,3763492480381300689683561191107,3723878398533908756920510715588,3644650234838872628229737813701,4417277155518394959670354581190,4912455596463784758257938601671,29856974740725743914825768683083464,3307908780684068547398021355209,3307889435804919377075756275402,3307908780684086572792720856779,2753282622960706511864854681292,2733473164185317259833700914893,4991683760158784831759117457102,4991683760158820860556136421071,4357848780225334956892925728464,3723878398533908756920509667025,3248480404358026903089242707666,3248480404358026903088705836755,3446574989898129970780940670676,3347527697054273456135469602517,3684254645279851767947855533782,5031297842006212819711761979095,4991683760158820886948710455000,4991683760158820886944415487705,4991683760158820886948711503578,3565412400770423373424913290971,3288099321908679299764377229020,4555904681762703998716461061853,4555904683533645479585176229598,215350837716757361802056450171237144287,3684259481425906158219733636832,4912455596463820795851050587873,4912437462133768681051288770274,4892646137688395506226247964387,4833217762395335503453115127524,4971874301383395579727426819814,4714346501600092891192249685735,3684259480983130226464554358504,3090043418600422826864725464809,4437086614293820240499064182506,4437086614293820249297305212651,4437086614293820249295157204716,3169281252668908119269104424685,3644650234838908665829293299438,3644650234838908665829292250863,3307908780684086572791647114992,3307908780684086572792722691825,4595523601084369933857034868466,2674006099871630507778622297843,4555904683533591429792578017012,4555904683533645479586786842357,3248480404358026903089244673782,3248461060364195340917863094007,3248480403177309174984658392824,3248480404357900795702069696249,41216362206317068411627154429089530,25962603507745050016945417319618299,220665883688486002845391156710414391036,40242687689799242252902669551703805,281816538773338265745710202053815703294,29856974723800339592255804840253183,29856974723799454148540266781775616,25962722379003041012127721604519681,29856964829951874714095794441852674,3307929330356966659838521579267,220668399459958907385740074008964404996,41216391921713714539212265485670149,220665883688486002845391156707193165574,30506011848043778176238358955202311,29858083935000943687647064321693448,40891873368057206489992163032307465,28559851261624356414445016544876298,40891873368057206489992155247580939,28559851265248772581947881634043660,1408686130622419130267939196622291745019611332057971595599732387900146549854463114137303697632017225840052595156384406705819804079885,181245115454917082018488752111769658049384592709390,265862475865004575045682733644121642768,30506011848043777960030392737830673,30506011848043777960030395153749778,26611551472501989533895802172479251,999812544253998590460794385441513639343217746919921428,26936753373896771997313703469291286,2896563935180329289225474785376220488996632,353584789282056866021444330250694629146,26936753373896771997313699174061852,30830976061325863755319075576911646,44706472274585085698735386608454038553163838816492098931819605376686227023433151381926073708050460941830806585078681549510431,24578585761104578667632721062213758326771146633702640945569866338157870461653662723045097687725428930359165846412335262194109287353128738,29856974740725743986936152702031652,45284896247276553222872069384798760519320572803110131319188858272094702415186321994874106216748111971681537521766149363177254,7602057936872654852432700430013319804888357645171176871722,233962301564917944548451073376853661483,29856974740725743986936147869996845,2814898823222011153470953464510555282020142,5531221893601067047596593882825090231511881520,244591987919657472651178308204752181041,212690516020836410021178806148493481778,30506011848043777960030392469329716,36348613544294975356125141701793590,40242836246231324721562065900443449,233962301564954213651421258353375975227,171958756209758960140218473835594430266318092159285242774470166402642813258838582368011686893463714588572512782827088265928087357,372204367015233805325378681560091400000,233962301564917944105729211220783798082,25962752096817538851017283140589379,311059148824479106846165886140378912581,26936109651121710621469840138180423,690804603644619989337253196216660741837211253913047780777597243560531620241413409975442147066748972508881356295608137,4728248030571272513877362856824835262816524107,204715715834672574343773432228915320652,265862475865002155865607695309296113485,2918337352985941592883281858904180409833295,174443973988401363246565036099699655027577094983116954663274223440,233962301564917945138945061923259389777,41216391921715633288841700593538899,34238985495089327422093531833014100,37159860451945310204367207345002326,1377018815630430556330556092219878704823060078260229975,680954102095521369534183436191624838385941319095431419110610170209470189798539107322588580503027743598679699298031449,233962301564951795799655930503409702747,233962301564954213651331188558778079068,25962752021863400093087530986477409,4728248039213607473803321072649480717419747170,212690516020761455292179093841878456163,751327671079381300143742187551609514912241527158019940,35957838158070603951602345933139628638858858880046782633809766,5031294214637899650934769096552,2308634438760962176933665933857890873120617,20991059103942202702808986209395569813312228034336093781377061247175927551948055462431863100793006515051490382616056377218923,353595011675925481313622101479824365420,497488510743559575702609902079183892559301689261052564498961262902677590481688137701877488994490138633268360646858606,882052314252975424582828020148779294509646996584400318874365532017,36348613616830967308897256181634931,36348613616830967416983647238526837,29856905399157254167244872430819190,212690516020829156466243086382749718391,41216391921714895419063365491627896,30506011848043777833923005833189241,297767842154857183824535649307485181818,25962752021863252519134941309998972,212690516020836418285482280756957943677,34401432955729326045929113350575999,36348613611995264138558121526695808,233962301257902770029004739477326796673,233962301257902770176578692055997323138,337644682622688423272516633379289798531,70713415545545460784008519118240854196401973908633625456547721,4912455596463820727671933409164,36348613611995263976402144514283406,1916619174419807806577795081300183672395663,5031294213900534264751002130320,30830530399283615051696364278159250,253903155380974455616898176337311635347,40891843652659379770786331343198100,40242806545342526317202417183528854,26611393006504373730557868005103511,204715715527663444600999124053932513176,11330096293040006539402480719477573655202961305,3248480404358008888690196354971,88431287059663199562113333663126607758584455468956,99064256413,5358087406120805716087221327775,19148842992262549350840910433327008,446096283949101959950210979,2991152096374000095274051377060,311059148814575586827084950650304993190,359575808550021545641751071300835678119,19797969284462789248712895581132712,52093929536524157818796,244591987919657471765212080543328802733,5457514044748512440577073395170968007758517847048965938184204534005701936513139678040006843412928137751233055280882358190,138253991962742876746046859520825104304,2337505251030925999026462627763,29856945013238511299404877673174967,28559851264039846780347651235780537,289791500574969112473386972039515609018,343615741612568149783125404800753407932,29856974740725743914823576639248318,26611551483382321910427464744835007,3971604240612295381216374364097,186104252313359598467265745456709507010,249905249059174629048298761330619094980,269408099157023010857464874322448136472502234062624710,337644682622696886934710375181049501639,28867913632688955832885666729829324611443595777995,25962128096455789640779783964760013,285803329829580036330057194135986018255,36347989618887069809970807240136657,40891873363220765341772897511544786,40891873368057206489989958640244693,10589745516807471964768205114399858604176746061914717567438600171153610368634387431848974713098569222417352914456382014360166470674367527994060281842,24942005123252382112912308668402947862257533823722237619366584474123254604464422896751171616467249502676245672681693432397047638960216054,371664838839357827371207470224972388096996745358466025263509472839685879632745011434214348895630435541107908008604491645142013947,289786957275600186021736869247859726333,36348583901434321181318742463748095]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5052692909080083947809481843730990830737801601865582900228481100906898884853893462086259604245504607715217627017753308744720357961593844474301650582621784762966230876455977216328972236975147684951219631325587012547944396178618977657590089526637973446244479719972314846622937079905003752710751298998917655944086046263926852499880175488031694456817956433056460195660363381140292516849722186832643195046449144247977386785916024541974649233659641296304120415559254874665571218815653125108941161945479674500291553090137080865742057505544199537993142123909647875197322914862468897314241153486718940634588751884909542347515641176742039001501089930864058742884205298117488486204436259356004188919773829919074098307231231529576455034917571490992216598840485941770293215660392477287763786536835428321265976962058000236808926282788827505881014389032282392840518284236859936176212611953435714750101347710200319656649699731524819950901541318146487950664530580278791512901870922759934786629292139542558400474772174260649732779082530447430763577337815374033311175499959085151477870911600405262219363532501303585729815005194006695196975115926789612860506362191455425380923609701189753178686193843518737297942985936322307439409765239358779560309594033201778700300628310509644705921715587667801691905727649843571848121301250218022546669863179464173751449479195327104724718271335798093624373890241507730059310533857476694023306321628965889719370222823483864101828691439397967960889006563058559828943622629427724095298094333664214439932470593346055719250482657328099980318195012091101800708452776659887064226314998825468922398812061350103931475339419871727892149194073743781983595619307433589341710296436168243605461997977091082164869782806151930361481410904638972325541246186178227042522900734765966461706618272639386604606257255881615007348914165034877208900537177926352110416636018150165695204811492475306829150814133659983024577145373603643098070431812929605746113258100253085896148632689729476115525934489521069651766395691838241305714240682097829286295986669256031529644848438216689305920930691063609418404601397836257503685332142462564878895500690143699352479855918831528199686462535816091685423609045875785046172108562155114725700784966156834372103407902721225231007391129696003230950760677911841572103393790071281514497935303912535442797190413826538967312773237205965128001101608700904443190405630792142926890929968995680591152343886714443450936571210367063239638392155758686197236846177739357226231992181454319035484746198020024749319955623221704638124766455828108615181386789808452639265929765331034720555803155548706666719650733611438373410701740547344343332422581960166616871092655652494423574126977700137456589032420075283586799084777740981353045439450268821079253290170226296064128065784322775324141857190657345215315175142580399022777463197021624332619026245428264903392938407852649518381630996673608364074709796292775722918842361133218808122684519719704470972934551559414084135710293460248986305780314079954296897455012403377073940815059570788420531727990237025939576991647684313608149095111654668884548750270362999332769741478463582792617454470868702484946885400385172578283213933388744464689879721343767979627248552446578254434723283569101414457986512175473273145591889817286195198448985606037152028120990291729898513789725677137692139095088609895928336963662561702975979424379953995171782869722293298089332798882516948649543635050471346488595870163399771836189078606251667677908462714307691528796569494487643374808438563595616071918699402284454409332060171270988983205623584131533156037024220159718643875339313643508086057598976676014559523623930577699516646115034637209355207229763109186979070487236959834156267816698193742558677965810413517429423377675811921268535969531113400519412943197988685962255303474659206449544260015010942557934608765297316232627942423294410734107825013906456525966175366435837217452883303388095065676450173999072316200073057684474412641423157473691928128080593212546594466266852136874299756092034394078878867470460045254815968085527770438145203234591400036311010563149623001200518992893957073285465253107323618753022461211498562581029780094847304200501464818645258449918387342884728814132897514827698037119966281342705078193921840012451141109443055822497084769747040247114291056451725102767349276443391894756146)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [29856945013239396436858044321011712,12163081962518817783149456122192284835645991449880456337412,204715715923878005484186006542571313157,212686865177196978851373818865549481992,200727545634048443732645679314963470346,204317183302692533892229663388620329788814398055107758021579142172315848432482513233072082103570793437670626444708499900157695339344884242450,25962752096817538850997489246410780,30506011845625926320801133582129185,19982861651988822005305422273829230809980508195,281816538773349146078086733716388059172,22717804237470210811408947867818021,107069113233770075964654000251119853755270839671903934306424873,36348613544293647100473243922864171,3723877189608053087101741963309,4437078158896686718790319642674,3723869935610413561348873787444,353584464694173729691511836379152717878,353584464743682867896637870471059150904,168093117060717443690197038956795666505882535041081,281816538377193826839723596556755277884,3723878398533908730527935535166,353584951580955029456525739244800514112,353584951561122601090581810463697344579,206045106198746787804854419809362548807,186104251956814728986137381747525163080,12163153803728328577565910284213938512085850501961129138251,40242836246231619959664587495086156,269408099157033899893044085076450046244453651451058254,22717804197571231167230731606038608,34401264526974473574346300805322833,34400878286054996354937320522389586,29856974740725743986867969826723923,350936555684355638941192705867319154773,40242836260739172552926703639763030,25962742176372263093350481607530583,26936099727048771907200412662765657,41216391921714895004714603023603802,4437086614293820233901189404763,354245183993957794326849152608494524509,186104251976621769467129513556234737759,25962742176372263093370273354127456,4555904683533627465186666748002,29856826167367962083766625080088676,1341088528850547207576482719799430839476078809672063079,1377018815095212671564847581162046186099149934054971496,212690516010925636152086164764332398697,3307908780684068547398826661995,40891873368057206742191543141800045,29856974723800044570455812831877231,289791500574969112473224703885473126513,1408687486448392713068984534488268707864667199538304837540841074984657537368172690256611001885415049091849208360889467774236954302578,281816538684202956582497904731738085491,10691527065739337668168565762784531091430911583823256098933,281811994919364948582176132473665362039,265862476172014913714006429475520649337,227315350279731086245170045999448266875,212686864563100137711684613937781184636,34401432877147376757435356195068030,346274602856122751956330644648507906175,25962128092829455029901055595911297,233962301564917944991317048532981880963,455767690506018993347860614,26611551472500956462171267321206919,10691527065739337668168565762784534715551985237901076338825,65688699906444260545565354198087374966429657380695332562815935070434654150555389491391523542270987728610356467852,523346077309943452685067275791050383165622362013569625855794431030001265170459808339816268925968241630019488420305038,162184233775764140360870569237741705360,25962752021862366931282220647487634,30506011840789780320504644432992403,29856964820279730161315023364266133,233962301555033768375573541551139199126,4437082995780556760637812775103,186104251986539796891247931305524664608,36348613616830967110710281245792545,312791456391284432074672837378029627084492551882692562457246560369981735895279098385591834641663612711461201914206535,233962301564917944548451073376585029960,253903156490171148372711856178913319242,2177924134394696958790757577728824579725643,204715715834672573900997489475398572364,29857420400348812579478538015906125,30506011848043777960030392468412750,233962301564954213651421278145392122198,29858074087093430806254038289914203,206045106109543777467506034965490145661,1137511577891686624730932940520992638815472457087588734,233962301564954213651187057966533351815,181246186805370930926867942350519935138283427993995,10397647096151864567876851001816482845327007452983586199961,311059554472671179879322269063951554970,30506011848043777960050183677712795,281815159004980933183323050765439998364,30506011848043778122126993704917406,30506011845625926320820924791429537,3723877189607710771739761482146,30994037522091017587401644041542052,36348613544294975410161736666749350,28559851261621995177147189905332648,26286993318060046896767398479763881,171958756179494522737785546462682097780714273932857860790982957507342108136531141862463830277345852763678295307175830896706165162,28559851377683448706738262462962091,204715715923878001794837172006498736556,233962301564954213651349202946281675232,40242836246230291289564971470723561,4991683760158820860555331115500,717525161574549329067330228589518008473068374864370425005232396785,154929522061197964722051639129158319831460158380540,38182514079275647320067254648285889149658848944505599633712334768351475417934823675923146318831379242721952766463]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 534260050938657440785944443865243196467899821989350315292100087312956565540155193377703876122009241257761961565021674110442895635372669522716096199992025483324178123395810932783584960981562405218313286890286931073034541395957964689276899092186966782361192594710280376149398625173828471739241800255189437808310234746072358240507030138982622151992145371357320816730824154400418900190835412095551922257799484814912213855847384107904429836128159456779106745166988746175981479928964720100191302864922936221193443817651016239162926069697262170880495196728095112256993649840580415336321811963352266906941013426967478907302883649129902427629702704626601528490400355013333735274890778657848503988658764913444818684906265474259300348647282256280848784040978795130335983213348498974931121117976359219779856401725480484597614824823865020511900548962039741887808018308552046448704270891053506284683200333098184885714110290711167649906903306572216137424511390559116284125029812259968744829978447682762361278089319741428683927513743014839627460773295739888045797498174639149186601550764365110534226777101633074440007483057982496945479429966428077027043678216930592473300181411046962925842243905100984857200531320796209042665317380087792125327850596691436317567466810926026900153527953081065426852397236034910805898371886735970141199551617136497749301052234985738353057182306564546788365254158059238709624226272487574517118537070288887945847756981468576933769494739423248117615041190694179948553235829232571943919608691652126806869930416571473335011820446460491760302462264872381278534879368225636591689918296415291807099198346869998336364948103735445458723261082337986503804652163526367677181422451977744677323234546841364557488963343748512232951305341305779774265755721273478677078717247671081826711909064393546687083178052135764886946699072279738604462230325125388248448669240874749502660984973721669572768523842811182767057714580756936771949290800286174870190278648344639178422480733522547609203637774708196043382443701396298570029756891714475774627235844988805938522826122672085489558683907495555053889928592856986632969633357249651633971634990287327456428115594638362349221137754140996513180621555368779908235773890021541542637743438048862907582008405622786957533613274882889520912253417050291220357020716829703928614823916861130225036168331908753784508230477197589341010995517986338646564374737982998183780026714921291805854601864725558754095322182662329391040556854988908000417558340753190273140347980743928365439725828879747677865467728469404035745557146040373350291626289874736938394321216298542097598418712241251013460313539560135523033253310079428260719644589291356504176533996202587946368996094891664216955794986000104133712655077204194431104303685191800233255342128485628574383267849445363788359607968736441728821719596139048873231127812509392424701013205630521593042294387811904505507286694264211372645735242916112167552776865653578931784862829175752429627664044072842069879934585762910449633240462680361287270219643931848704792569522134076982291099930882967445766150519384030370391544654410355579353298946381663319209627523704861636011076275590611723361640469494152274848723689630817288624956265025527356823379638066181366713967839779246978165285562035754818996135548871500387558)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [134472424053356799471116692638978624781721787177476,4912455596463658604682418625029,2177923469780758495919401224712934495099400,25962603507745050016945417319389706,3169243775968373949579543353870,281815889647099267244372945263656180239,25962722349988821341376621411342864,4912447133983083493446827645458,1408686131861999970442133991251386387738585117037668209902577744871901179190244739991752058698366198486800725271703437516095839377939,265862475835275876673440246468148992533,212690516020761455144461021662589786646,212690516010915964745421159140854602263,25151990551133297450350774944733722,2308629781919687460694900454526919250287131,29856974740726924668573880635890204,2003795266946496588838275863450103894022690,568963797081644048095083763907171270306800912259931554929921934172954333941680298312880576981050467654183,28559851265248772599962280142051881,351586728002387962581041538487933835819,3248491284690277327364642052657,30505942510102213371373159853070898,30505942506474107620828778805762612,42269383506330724808859309045881397,5568289090780234072552249394366244146857734946128857996949560841416177278094238150087735242042804791366728067886356732471,5397724465529006885500142131771,25078420472203291659669288080510009669317029052876392552944849971501012909216713771883386837018499612600085841072508637068789231411894848,200727545178482882498184913062997465665,45615424231671677522348027038815146039234775144592271928831182669731905310804477667786700821967969614105333127778661042330179,26936109651121710621469832621759053,186104251986504738041974677508349729358,265859879686846611030567468710196943439,2177924133907869592566920800272141586537040,186104251956814728838563429157848750673,24309178997251255822705718412284461816783936084,38013280590585171449986088078054615306389782728895640800771726114862407893546786006684724441149076986620513017997507126467159,467725722168228990297598725430587847305389067205243323373714318620871252580953,4536115777825355249546074102362,54455112777958980426331,27422946905149826026989546490665565,37159692092101738334143883918809694,484814970777868088527395423,23853123972656866553195402505591392,21905457970150020451226353882208865,36672854840491326993900825301064290,26936753379942138965160792841165412,4912437462133696564074226686565,49906493750204101254237678646773760704724856112277213972086504483601389832815453317080501495053330701684444338790,26936753379942138965160789619939943,25963197755239945819331059543710312,3644646608061449760358647896681,4437010451524300507314308258411,4437086614293658086721343986284,4912451969686361943163406817901,25963197755239945819309065552829038,3644649025913052998207131884143,3723877189607836879129082042992,32453915507237153225034192329906801,5268813058533514346204580944498,5308427139790646515001352919667,5199430377267353556949168986740,3644649025913053013605127527029,5348195982444461412329622477432,5159845313771883211573554453114,5229169955971864506967905409659,5397655544949697129464526445180,5516497788721093635854842370685,5149944211604387308210647145087,5268808216335991060870302538368,5120204632899912386988392815233,5437269626206829298261298420354,5476883707463961467058070395523,5159816296010221388152397011588,28559851265248772473837299709254279,4991680133381109777699910097544,3248480405686318590380841638537,29856974740725743986867969558223499,28559851264042208053658877703494284,3723877189607998975727633209997,3723874771756197669658719722126,3723877189607836898917606005391,3723877190198438934259764468368,29856964820279730161315023095765649,265862475855098636879760462186579237522,20445897028229885302797323232221843,20121338831472439782021949282228884,20445896999212123640973902074780309,15577564092362419610404890259659414,19472222495993072064118043697126039,20991059107636591813991512919384085725868907682410178733618827850309408051766600139700780471749828473422390177440916974967448,30506011848043777959997407119579801,265862476172011286936547585587996531354,204715715923878000761675388690687990427,163707095806951563424863613256323665909027014187679,168093117060717445231679977085205206027005300152992,1484759985806680734566151157740958848232116842340293281,168093117077052328071880808247320090990790454647458,3061200655156341463227179279109068066360442566900994431647142866587104467276712348108343869802492592413730087528890130849689227074212,3000315644666086263138759895289765420748426910492562385016546347570138416387389922961828901806927811724979982478437479565537505811109,287712548696823511594807922165166404127634815694306757988789820475781401754141589568742584873011888215084737968490695952529726119,1484751216127785373919611343037419485392744503099005609,107672401642208914133645998553317784974322143137744179550034602,8018640125298371648628583276133706431745486917439739508083740846352738236335334613161368317950644743068293804,7798464258163324783513944470184706085429016678479584520204932317771593640230840071586646536852072677159049901,55635704398676391729838,27422946905149825990960749471701679,26773830569670458128924066040617648,43893452080509369971880380652952241,44461359499843887198057044671306418,45110396607160740651623356712458931,3169280052007283877461758483124,28559851247114885305709853414300341,4728297049178066305686955455784187424462183094,5538237673630682041812054369225686113199294231278035574794946631128817630019540756281924347952344242266623422323191028407,4728297049179121278206568344148675895746468536,371664838839357824815993140167041502360449717990689806306155274834713100211124009461404511460833657972695712024443103722506132153,36175689439178211602841282442540258445528613886650,29089811885990328340584171146798300620327023355099502910734505279265976520914372596214189700293289253187245099291029947914939,13069576964273974769410437655799813804353867091960876079804,26611363294734209913816903898602175,233962301257901561250759077438902246081,212690516010896621932307325074059074242,244588337076039802588686061849445571268,43486654931369753568252011012922054,388070205934956382462778057,433460250674418546982389463536960406321280858315815842673108992046623854363295817366721396517196307286876162420218571,26611551472500956498200064340237004,101212265165,265865153430275555696502343447651556047,30506011840789337598651277476895441,37402674907395443577681513712720596,10397353769485944045553107433351296205374052738488849406677,38182550829008197860110573261796334359067378618543662359566571209226461569766071174152758088931936202818230262486,186104251986503528821133269484504783575,186104252313359593744520944820638882521,41945746405877330293529838218582752,281815159450642974103518793608595774177,26611551490636024402067829469485794,23775104373499049092356833955637138375816878825,102823140074,43242770778445114142980012639427307,244591987919674398055284646012853328620,186104252313341461628114156462893439736,3723878398533908756912188168954,41979636580850329333320710053925838083168611997217858152026071744600663487038328429239015757192803861714688833220202337508102,4660951425692828062377719584587933953513847194613930807563232524699498784433011516965221186258891187932994311,15745153757304405338360521699106585456322648863,102822353696,188919649959316047218194938436121350504180707203878,1682984308894766867571427560066601639717195028989915244308141803769394826399328379468387188031515937776615008119493727001012416920736684260301607,312081715930307239253539503053523762946598131784727111927101332250274012937022745403320526678577141975405732028202820019012344623,9991675835614252638611677436961386096025934644,4650379954429120031488510843241286644977940952299384375280578122656081606265706585283241918209678419089763925299243883326,567673334280887241798480661665839364661995793607465275189539258936858788836842919836414563181080330992418873545956164,244591987919657472651088220817162935109,342954859607741247245969943277908433734,43567457716127399983701145887611719,568963797081644037153426157610486720695726825759635398344179227370733002621351303029266210793996781984589,40242806545342526425350395924061006,38182514079275647620456727862474545375148923940109432587687820214410669785402086943139591633611675148993024858959,218001829662727834747757170540064906064,5437233356366097427943167073105,238303738970032769766065530028556438799085515636807688049866975330657336243368893210992009875315893772577778695421656164733131603,1595520251339349529329645314714022312812878806357973846,2896563935017990779398043879188531699063698,13045727517036719166927110706241671148081301497456006077331,38096396762232587555865415244998465095230658956546350204724865201938811031562407515336581902268740650485827087618518531808162,69296061313584868383603596394755744762908077182343022549106015681140461977813633919003057413412696959608005172172,567673334280936520832218437191139435089317450682438788409020314597526791039511994670845655158804713771801862410968041,567673334280936517004429373313061610615443005432243443629998861411033278903956706401353102520442635154313152831790066,508657547442875577752243811353385100312873542181286808643087748551109689346797080367109377552393167362742844628204464990111568410123592207099773467479084384867722566655]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3470229042221278403969000032555535685928744311182822774021844961610214642772935996062440913477709026531870342776171632535385321166965967418202087926438681223321918633662369177155166404743917618135520833226434440956029953929966101405014916305705463909873991651905508530171963320128010268020205242252182119182900406130241002426247276838334375869858735604348941966840617217545308494678638882648156930429297628195368992378897274036210190101729551425620669929929972844525665620848521899453877882128610686063149124525687313748797522249708227425738784086829961063338751909361719904863127011021473497329608481872381858488910456509055894464419655452597715067231800529659613933961724738260898369897967935953020613375681799410112266286480321290595972353383629642028305567679916273520753990952926494629833726057005665430568314836203365876270499391458357357991266586328341730528869323793011150040077603438023489172448572032014667812019962098260135428810613433295783114447177102202628495193746442214634701271122795323904499724452545434048445722917166101559226916006880346513527551230485761989621416922057139289055811708398354466083891366399677958723650266724358920100076597980756814085246439843771257249258748493838963301545765946643587788856004614433759315596463496861900118927591915736334021935030936787298888063048713737519443655586843489117115786632361403472602467929648329680661379546014193055864519631845685172687836481999268134821026583018885069504218174716427457273723276391295973018210882306776809282658022601824589875965973276172877089903790075802689890581858182743459594040798963440457581301960681222115967715475375422677047837937271960527538601120914576359278061845720841902242587906580734425085761954583967481940122679475069001164246674114672626748130332543269467365885422265735422354034278600882742349589586896462575690777916671353830534063167230062984311499631070295818563311429268498638485522099433255704759639105832552879983043927859219278094913719180681204919402434516788497560648692345791601382605699876732987023376948949142539069381621713346565591528092884978815074523946772925287999467885977269150961607298644304319816679688134906860624467898702166509081460232329780587166313764462142885062578152926260992236465959581450387330832344716004764612153550962564276229380431808705135322762227657419944895287297750187424426123008113127528641766290540915521766551601344312950194352191901552842434821621827859134455353071833475517383525570316441520970171248415959243053231368796957561919536217680351818015569690757565953088553964696680697277861130104346094910011705255825402027311821935635802157797891317287227015377037606553623157413197786489170870461560021908879224839008436789178910750949987121034764441481620079388219561303211006615712411950819153531829794593368366446132180983009580947534265230373997224543827454423113042962885242523744638285593468651321311076760675440165497882633178875818964004351032057557915893841238118248754184421766911625696238852071690062394244311990098434778974001892083145490025823318189232816054187862848509149181131246142450128872237598199614750239750085629661343297990115209771974799520324397908297877935616874482334860027785805956409783804612669542709945851017986444470404865750203829195736526908463439303182105724826022413344361573837884134399951994611949690174372479065205974084386260154365677890599678215399263035107938849491638910766094450953411919391150366539187217750237195058466184395926556790965169985396213809790310608128073762150184780631942682254385363243797838999449378890777266947024822111313870)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [186104252313359596696414343177611484332,186104251986504738042100789293032381613,38182550829008197860110576245735752817787231550837151240491611811963366353852375816936619447888918278018483461294,38182550829008197860110557844229600376112632381553449391694471333923708130143280813029205180907807457566580120751,4660951429520950776456411530160764818334436555211365738117027910075752772574562218310838747441097151883615408,4660955911744498538043597550510953739120019505193821996032613255586167958170745827631949413225475166376664241,4660951429520617016252373181407327278949842698514987786625092478822870827744890340699000331319947826324151474,4660951425692828062374735645169475233660914901125049882522629787794714698128368733103862229276815987679796403,38013280590585171449986091359130951265525254607873514762157169655360557782336376842523169206811908884976332904831925356698804,38182514079275647820746263643920925208305485262978133284846284686843981451284033169364658828921931261196487466165,4714346501600092891179362196662,4595523601084369933855957097655,4660951425692827952360867083145107215939394159914745865051608885517391406953026133270189282895316772490157240,38013280590585171449986091359130975709956970621706549983505430567898490399957100833758176840497301137551930064872399557467321,36672854840489556052283616873847994,38182514083755957690956901711967490036265337352256500718033544018924002485954850762318628658892233488174231428283,610769278558225063692659079303642882952286578860364747750979537264054915930259923152161368533495844872272655023185084,492563259969041623048085030688478387298321388099910718521170729445303891920718159441919545907516291049422274236095677,566442021587281271571108357186901359082456210537192863952785833717491739291890929604034378217559937967578202469670078,49906493750204101254148044587662978264894442058554287387931763873960452592047763156886606518897680130782921858239,5124464893285100517030539279817521365324115174750205123227165714094644037761551377203038617838294036264071878796636167360,29089811885990328340584171146064018408091493608008750982636290701870341446735814719845271907984901608520155622465757782318273,610769579226742023794915014056171604857394722423691191729116621396276003946157437321343276689159798432624469738626242,312791155502564727900130119213854091696104434212045164883884276819797239243868106910885182536721961163987212973481155,2595390792453433684315744231421144479169847376985363387832544056849782687554226299469964917874787409526239129988832696626814319172804,2551166169543123662108580884079508597149526722314132748539132633140882206177599347987678637559501617478083878174221072054713321626821,41979636580850329333309511330214949062115824785815015930635463517114490239363828483734196797836903056987784445753844301929670,2551166169543123665802819578442086073953856585218985577904862277113278096241202387880071176392579782178934693041475163774322783395015,45037000258981562813850191506578637846322978385975591073367018446150468010406737833805731721705420170372920376121668413791432,287712548696823511594807922159971550120416779782268272816154370254898430422103006043230407432752624830231885622993551370972404937,433460250674418546981655181324724876574190106387731113009979683841756576266076678212162574225907675309703785384877258,33055360824659058491473203785009063153215193490229988168432147739189323383875338300222643405544659161696369719953694054784203,13069576964274287034289060568319288050555597470766064573644,26286993318060046896767403043167441,337644682622688423272246417401647570130,1682984308894766867571427560072759556001022744332707547204055512806739316149520781922441700021878986426302454408560660375070925805117292079586515,1032591779732478683942609971683557998581350999807437900315766981425346790526882108167347194228755438607613,102285483262,691536856150839460638153431867516357745923,2052702877929124645903210152585007542148360,281815159004974887521045105129060310282,30506001937268728167679700815879435,371650791369730738567002989088943488854795477236341619855370066495982633654743350094019020330863914197028423542064258926034132236,30830500683885788332490530710002958,26936278024267008336379222115622159,23775104384798785130743252582226646408129256741,69296061313584868383709527736870081192380897485176341852923922873335695166205439546905086383886590333826787024181,1595471651057511637145781069908116348316134054427729206,1524566032273595368054529731136138279755063,30830500683885788332508126117272890,5031294213456947671858020261213,8459249431034835855517278787155967898782725839666682634487336992148020237661464890517918879184050267395038619,43162681099136562338838328634252752,567673334280887241798480661665839425370398675661498741422723798125977349153711481033228498598361889572899491588185579,36562082837719438839531312526001995486586093212028161094688242,9991414494102617751018983689755499596302261749,6969727107101964836262549043164758444960838493881743400691157763726847]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 173325167742007851797288048228684793105100124093588126642341103217206916881470775174992186781679217195843719627741188066289464796605304247580124649818337436053018299957555572056436323434279750921294614987292996618285128325302683486002444673295371756440110088687271807408230713863617968267651830185804286089239942431750770110877517274995005460883131582522577216575575950744388765060354217990520174196883302810379825588760771321048185604355312086505763061450998123640268750225580573715185354094632217411589127800437805168999166195094741588490349347307290145059715584906808741902999757702709294506075858889167591594354936376816803435370587484681607162219897018504594396032180639739620015110652559711767913470957120768223487410944751239166847904857317576678685296087630271702595053071735953132944046371585428060139234218221892525336386011429831528305545851412892661938509309951452703246167290363844537510608496912639096942238746345766705684922318944482185717956841577880968234126246436447815759751267567118090589986275891495066361564237974755578520942999868442080740860652034526139766950858099059927384645023833165417030910955692022891371076714073109472263344138889526691608110569832425331402087380715547921675547745029038071662207244177335250774061718698999564918736512142606250813120205108939306084359478601896966832588499224895767540057756581892941580408954195120923711379042879237587092343000810468407547822720587778452215720677110027564784159386793244625430831535136244662301136070812761907380610950628628948061181445285866722453500647479113944195638985205552088720711744055197636290201168799414196222703480010695387741742875650524630399722722438829856415966791065945824312109867187113149763833942465426729786844082466651981408669433458435444409244065945352082669177132022575399085579499491196716839465108715160250421824215818653751292209635033576505027605198953558825990888411412594966292922811616771803290745231635088018771290833496885003230682845787306578949917679632537477344966486231851630939227137986168463507654599461533664843469008144234689529168125494357227395985500020204016248523565064483129026910737301603973457364998359800419311641129069986484007502675458295838641751777422679625962050404835376013920304778763186422449456126903112840490164313185514309025906225063874033106651684997832554464322565655569939246328700730045149750122884639364949449713083733480449350945658319969626118988220941119616303999735984997397863684398742813314671577277867407166082638297159025921590468534480614167585451085759201634237402796018523802600411845036014945848657875191339567863954893875297544581007800982943180928605470095490729579089238886024027854167430533359413444193048503997244473060794716229760303520902137096295496167330042782797495721146738744482931093272922222330230201373609156271329752529036708755077891405709725911345040200665131710898843493323388990114620472481437234774619172708696653590941006459094489067164743431109611395729228164462522457348607145076759367431794972308056125290227097136403672536441443268829634392008)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [5003424393025470658926303357104570528230653053510638018504592497253773436703676476940845848073702671506168913100764454444,30912610779272366369140161559666256,312091135987949410575383321309856510009586971336092770616058058846293242276373161040208943434606975293991480992451516414516371287,567673334280898441343812358794102191499674245015605600723732596510942216450450907004398460205004033534704593387233122,233962301564954213651421284744609406819,38135495875158541759650674921643876,24578585761104578667632721062213758326771146625552507443744268436245298847856836385281863630444654954001871416190287301952026369385930597,343611846874858987872655140025574596456,1032591779732478683942609971683557998581350999807437900320151486337339499281493162665496043287723236237165,497488510743559575702609902079183892522248220705111381964422883977559328890855468916585735128440088621850404684144494,186104251986515618374477320955604737903,26611551483382469574447648922148720,656327848222774820026108501891162192159172381636301295725159895414178304754481304542913897225394450589094475762605945,8458991859568632265088146189532592340190940943953445921481184738089049342500756206412352709588911353541795715,194765655289047048917713679357084663038287770918788,8458991859568932638265072567512929140118371037219561926804641142384823145226856206061290612166258332585271181,40891873363220765539926882532466590,233962301555014423791446169010584723360,1921986594551649649267268345641602916655069,8458991859568465378857860888031707124378427390422531279356830826750225850544662795672782760009197060068843486,8458991859568932638265072567453639970380044845909155440624242564398134892871064578266601538596740318581858295,9991675834948502736641267041079621960755617785,906797336419003652508649063636713030553448410584999039299579320145570323132547115253024762368772733586075982197334031252556025848044379078014240749992910847]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 681125674468621416387900721992735386450072267209316696134255313233489568987685438605368514928311521960970530536874328886521337523998202856977693122994402928739193025077621475806798724855171316546689452612760131809683479705704956828752522372943173860106205136667798275081958482766728391789070395778761435395441873577714261131879224877919479579094464364865636278380001278389310145681388351893012353218970271672515365572796661089644571683615625221186994043328330283974922375683640947751358974152690805363076082955940299373162611524413521281120306932806691730105573631782107161682698646841289601289004749201735509119144033532680025686304803612644678908342141242062082468876236673067974245593925219304368531030790262213841367091676269440655782947546407992892555584947741446157434767073415373273708813706977580081026789917845293846620754793027110273368218547876325281878239761323722840435617557848471828186048749202098676841924683748990873175339697932176415052226943630253794571464375564773697101000264142825663566740970765674317190662913449028506664768879406379081383747520849132752764481345714322152821143137194696939222747789899462549001204121601641996548641173325946710767593825088720998394023572297663502045142382944678929176954076684206829448585477662588598223339193157505678362965017653025866133170340688983650590088543592596747662706347381074737664003831357749395114601229981379000515847765015786823802529413390655796858016194500007645562070400990743039984841903437914780881201516684880050741670409457814907268641553737736047338620046979435836465021024417359870228512966655988307560995688304019008092628464383960525935640620427374459761126794525102204154697998788856544618629401267304226753215422172240981189609343350028862466600748099412129106887598897421685387947978747972173823756150909944035093957487172802231216516318713590427916426109033281768556980108162573461636645964468879465530840861698795628946608184093585159725211349351327869834248633883970631087167504195172198054858904715652038524852383005639349373049972469146524548275904573109357842690548017597836210819922942843472059228704971723933188913265424265869387860334586654951585276907522422291747599023406047371373934998941798034433671822582630049960100442597067301998722820637462026188267025888984537779652351643088657947424174117697249708332236521210380556234306182049338394537523536370352409020905401001567616502506320169992137134220420197751497208960483971133994470816760585102025880759176771828012231931435528300459232015101984838746785085308310541559197270889739691610034727412725119279723140192057945926860323083744914463657670994354139635352593444710826107566881980939853097836709966935920812582839282952323089692788115878764694604970595568766539561114852914497675324781434145834790022675709488798621848157468787808051129515977196867393728396463672069357200266843472924741344776548203101971023241)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [10986197228343682773467206790434245688074323449950768472191,94768701584,25962742118342052648240021454495961,1921983935365441814893565672358310819504364,26611551472500808888218682208198894,186104251986525289929022537142123077871,171958921685580037554098322941529993085440377093447238555452723081425681049929687161494607809634766206233183431788386182492168432,16815589504900396403865275542078612630493307129,156867321842132405853503949265734344955,3644646608061215570974169538813,2562385145877010250957866170280516256513458449470691904420386584074897458883621736344840865448107884018326558664023974142,2562385145877010250961147246616475391985337427344653289863927082224786248474457574789606528280006239838213393082254205183,2562385145877010250961147246640919823701351260379874638124839620157403869198448809797240213672258815435373433556454973696,38182514110632894597155747336910634434958524252068101029116031459488826618527064954300803589275630982925109010689,310050951973991296439834667871589988004612968381499382291418975430602996423774790902183943693205628483964089729785972057096429826,612000591251831030913496127455607818197015776952284026040454317225233121020050654570034840000025369055747027228532997,24989711411647997950219589423767817,41979636580850329333320710053925866598688280553161464003299949753829404932027270272348717979156271842556124197099975989109004,4287253528399804622680510329774227045498810612072933040877243078317058335193753208089410384528363903141234175720518951184,30506011848043778176170189234282770,737271216802030819380141880538581342282176487652977604718802444569,523346077309943452685868287230284687135586363593736771037570657065680247034181930694352740926534308863932114250342683,30506011848043777617684252483952924,11330145295695090796410666288185233365271650591,18824324433768419273541641257099552,42269215117471162128203851665416481,10691527065739337668168565762784533509282550813081605513508,27098557114181036642074975015215397,30506001937269170889504483959415078,289791500822561956476607513468725764391,41979616405791543288730266356900558281643099909098612526655997073028121863287810111431189393658658129417799662740447562932521,5486560503535783591158812091441884316251037995,3179183572912907672899575456048,26043871829302538359198280382488882,47371563053654512607539,25962722379003040868005932969009460,44866799730080611750315052947906869,8238815992433418513743222082082706778061957156399894495962549374933882832439829154736090099049216808977539385,28640545140307069604022170619486524,2562385145877010250957865502690857410022720771114067106681543906192521529284085646116086522122197386024863824342522372414,233962301564946960096539601562290135359,212690515951475500046591039888205816128,30587775367369972208587614129758531,253903155390880393044806541060623802693,5124467356060831217440360699342243106127396045978776769059869819938051225668397881534366724585997750967721477979334877513,28640664045419411847888678006301003,231295732262874978063462175850573242700,44461359549411616743750903688962381,45110396656728470197317215730114894,2416733410593332912086616514895,3763488853013203693685460869456,25963197755236404044468907309572433,250574081778457597195904783995239506258,610769579226742023794714765271554019537170189138737796218372617847305067748974902170609943589867863381059817042977107,676028851321021335931922391493240569593447981265093945868355943617244216906699090268548403356802646818598944097018196,3248457433439234608620227502421,52912628256154607785846579751553329659935315721156937224760091660656961770664985139463344558033114395296357523798,3288099322646693184499247096151,1219686991570862150468904830243320515010904,4035078225666388976009912571400014948747848811314468687013498943421628577396929677404247908759609371979556348577441751385,28559851261625537006028346532831579,3723878398533656487157964775772,45367528243376085959823635098422321373805763733364467639876339954912707547509675561460474089398549542018425751463234426216797,84415795537784845691319311970782191967,138856393785606277432975212465941412166211096682849,29089811885990328340584171146064018408091493608008750982649777262043131865645616713207783452521956604138932626429549012427106,16876707997218406375844691342532963,16876708003264511321536722106851684,74707103424297147272659462350269997161622616874413671176987120242263922480427881234953678736292542746330489004389,148883677931155638797698606565929525606,87588520700018228645897998331171190035591585080974305145954663,28559851264043388645262002928755049,204715715834671364975213941032007901549,26694028038038880557350242817057136,220665883638975654828929671084488696177,1317143285667613187598888641217491863435376766791983474,26611719850481367213785215750381939,21294430418506025786934206514259845263562551551954648928952692,206045106109543777910245944523941421429,170161711596484910754253942039917306233,13143681514011552953858130199951982725437948920181880725884,4446975634582358083198315798910,5659071313357780761707536548616215840144685873339489298311803037030786691284700436345425292280200871630151939364720058752,1165254444261573980250573286358040473248132,18824324424095979590810715439767941,227315350190570389196951915093632983431,1069699889406013868998261842314,343615579006593158382684746884321714571,9220546881463655332781119686985961087558677040352052683151,26936278010966315509361283783074193,835991849839025084484199484536114397253372557699729398677564826003,34235115510050872709683082677768326535890818171243958452378193939258253717,233962301564917945434092967102612152726,15174167055802159977595197950143121705201767000933860485298827469388970698762214464397812886065288858193339843693983891028484763762663835,1073225370947643460831960507603008490054089624416355483292930772865850769667258691977247447211594742661408158745220945231631313595951897125167516,20991059115025670484729027490901858064464550321498374417455965772403712925473885882081284635175101611832008695813777569980829,253903155380969618437501821376838476190,20991059107636591813991512919384085725868907682410178733686234298995513936077436297295059777835941265422204142963129395028383,20398320386677082490193909546428674227764683188069052523489607203913140279902974402604676360863135738071508126647801484090304478545289639,612000591251831030912695116016373514175174204743617775056709878528726824187391848688143859470500443217277558154437032,14674587319347498625850054112343293144648622509,28559851377683301132772476497961390,28234342317245480720637465658565039,194755084605172463030075587484423256098856353046963,45284896248511473718319796531233285635132858985020338910444463245749349007869018478710280517538858862447396349753927944741300,27098557114181479363932744042619318,41945280904157293627733153740464568,348932491227475346269392866984326144442,50420795537760240583933042384109827473622100230594404563624379,186104251986525289929022521747618111932,27098388731364037204317985048863165,30921872737681517312216408271469517117265674722441001374629289798364406208,28559851265248772635991076624146882,353595012795028115630153512276848648644,11196291815866810011968004041531986138970038725,3288099321908715335158465962439,233962301535236399153582388585734087112,21905626349338176376777806958404041,233962301555014424824607952337401553354,4912451969686253803995791794635,9991681310043161199000316130379081168571900405,11106778465648202189361466863599041338678223353,81851853291873576542190746430924444743691305525756,51026487198542791454096048040819906768465581356629322862797311]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 683130269517413951274816339540585996838007488976302501419507653262902887814011350850638804630129214629523439634193412708383469640386122274465748427064183726197143126852251058452146324299597441072466895684547876333242209956684779633893433614724307417131980381717497781625662911389764910390679823980608021055773064279553384853734418519894466542121555366772732071787590354558342622322863797306117813815178981297226432754125406381059201365361136246572673032016073624888158911135900261073760647018789842490412392011907673869906896680373739608320628011823883105793824618603852546060803700604473259884046602065892194127097494944485116229946071232480143287004758928199610706439210408729560666410127409401903267286408042802357550905918618369092795965833937487539182139042317193713504177246517414240326975986087428962244270489684958208754518522353472670580889189563118645657239809718911334946612077287966700298116929216115210990186957357688748070285373193492777185938464884222100553771353565119969931446905049422337305316243925184718508061578007087217050495392783701577565694510819926742073063399352941915146967025244965912690643566478126878123330191610370048327531803712725971777550028562536992886228953003813798937932015291358297219247350228906406662157877306814143000251005028958839561166837547050940465842363748538023516591496883538365417204113850816835234570415099021129747086822738793936498470843380025079221717950461788817681839776363525238030169612187998824810073254147459985796999908738756247051774744136673061928825781496708075083261269909829843060296482008540537941337628303047012930630375631485821360370843723708549843486975832319770985602071179909912093604071634175220851232342487211263309941436735748675861222418185845706147670026301586888337674301089625670768890899674057281758676926106804079123566316121190601991528746009500237943579980438503617648536277834527809503481369470579491126681837549239653766271910078002833344520649245915554580602149688489206364656086125494889668409668982394869444774796726002887471870989850630335166893418952640718639046259006696126171543554673673318950749798386651431358729982510469760614708239905076109737075657769616961285623068476190406394306559132776592272871198446348261103380242016044287410261380964095967179763782683404616124842058020619479281464648111734881074977017727260440108553989392867142517302922743895779321741991184329070950638269735649473482396057943257809314084733540551376446313124436108636289308128547816384225238751563237363639477206352035889266619918705285783892109490891295188033060098808061876106013680773070584139893742581125709147733163107624507063329521676654633850148465034203266263062472438562321349356806520333521927371608560218424607979735903198040509381214437325436447692144917019026343064490856454369293524452138691641408874040123791797077719933528186513124536766653160846843241396742407048119912978631289790566497862240358264639720976456556436903308956709252489827492809385925646688416513916734027436580674057437221866693792722828777520836443517738517804136477692420028771831073525668836221062949816603438832410365496674032567755299121409464813014747951703934990264428422914777767510044839662700936702459346425403118395397550765988654883917120310559501110913843779785015189403148759014346482229252654954275652020856381451908234326510316822947142063229812)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [212690516020836410021160787351937491575,4660951425692827952361364649318886385490020931929355583597144573181027344547173507674994699203942089354224258,289791906777763158809924318839562707589,3307908780684068553995091124870,204715715527662235232439632857025094279,16950243382032016258489582540312572082906768011,24941062413523633851112560286209236928243490425753175337931293810179684499840401872939299563005914025908886264017080748210020902431203981,36348613611995264138558119378985615,233962301564954213651403263748224852624,121318374137635441846346189523385607780664565605013,16950308711590272831140363584301844052973494935,3248636355788757190252242936472,1426904861601494004594509655343955600065139561270954120087476120764498840277835671466195324455280616605802411925167504962538182255907966805975707,278644593320595867425281739901218278747926050733860478624069801983688388485789,19472222506878865271443247440503458,27423036036831769076487460338377380,25513157709174282682218376104739414928141933905928956340708010,36348613544294680118145767288316587,26611719850481367339888204340011693,25962752060549764190503218990457520,290370052970161854091564477485846026588871671232438962,233962301555014424086594065402703127219,171958756330810543266843704762564264551815568308288403193541465219589025163220590009069911753798088197376996693954895825690796724,1017796326450663813898155357799849828476367701811503799,27586176753566502289896292148355770,26936753373896624423361109497651900,233962301535207383605547890398465106621,244591987919674398055284643812219462334,5174899460915431592090293338656320070693614755900208011469391677189887214142749492386516451096644537749912801056424829631,58752733979435133547250044259420081426494811766180522652755078771607937735,25962742157029449979516414812234442,26936109630568790988305223232168663,12163225700840544527145403180251292755143472531969605378779,25963197756447100751516811624719069,106265644211640581674403900863913020803055676171799866053337825,167497494776553424652923342283722236643,25963197755239946611986586878255860,244591987919674398055266631612733235958,43486684641930401233451228752945946,13070103765463135331502226614322835946057890073998031692572,13045727517036719101590237639160722680409099958580824580893,148872563039990108965068207619275677008712637410788454973420117407990901260028450821060610323552002949308753852855790734898107219953722696484,28559851227771629343926026264126247,233962301564954213651403263746077139752,26611551471292030678585439728968489,233962301564954213651349200759338050346,549620619848534085873694751242061972731918870867650743377076527916,353584464723875827563219691251489121069,34014232647260450506971616765847073281657789413167633436292456676602258224,220665883688493256400344882080453665585,244591987919674398055284683396248675123,30921872737681517483879854822070529824324481022484722605762145268655039284,233962301564954213651349196348943278904,200727545634010967032489831789606675261,92084996290126643524791090003754802387687500981065,4660953671999422600021920370526890013530759525068863293740087060981574385886035023423529706733267447248429980,1512263692681178738877399310251343773651189259476161982035451299664538968024127473505411849503180414184172728771551843021915396627687013779350527]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3787368464742183498719705045432033829417729607035382752066521784945014261287217891696979478930780479383499578613521243890154202815002883564059197153121531238968268148511498901683628581927192878648977923198844825116683377536988673722430047799970254991836896136072673779864512369359627600130526427550762304711194024007180003676327346378621310071766915874514561422218267411908491566892025747362470507495096192615487931914701834357763311631936591303870546617381438719236071085815904700302576643414135648022235417746265316054807260611245649952586214209584363893035715563523915210853788049282204294511457153738884437375214749540717081656501654225178762826846390026665516502753682528252907940629985208609291965096858600421557215373710745593121047522932113916396498245575599133553425381609316430704841690435596434602534103574876975608451634420275797318843458670918097313110264225481383394442798351470874698681466211292713837529109991330314285044405057139972104585543178137344567920493546169309670319313022680224506579356416923437806787049815507315518746933477846473563940914520588050360505335737552762803643337108519441898330514629501407686274427817675888154110810368105438494219186694287350041715956251531217349934941560145425054372324101028379143447783210336500407232346544828084092374921935465485340135830121983803097812097891549077236587888194703940670610416812828469955131814422687263748384276009977067453837199745165725871599887378258809200778095141392950118402412063336435972700022804549380378510163907654934830141775095945110667786512158066681493703294103393928165859754301791347026498511811816857198943914420758963706390733540428439819227414316228131162087525808174531160368571241372184527123910078063479537917421996570469555581278391941117012883357671884389042837248349278258616150600731847052539022612160389432368661386658274731282615960005119833476457795906047819663778348704747572685467402360229392693530655457658848560791841260446575757044179190286750041641654664069402680155594109002558783582323096020670794098941587754565771048096591394643273708699370571814059671562923607098993888562616902509085171670219754153507473529664836739730136496101592525463600052354662451428809970746954554536252176700844231440714132788783426953490839113839154052292560236235216571126029150943212532475418726743346015405288697954579113482620646218717938923846642376403363577425188229161532299946382391513751043022262893407704937822052026892295893889323113220901364659502193963376628811407693765607288251995967533236264544290427345737704267300976733517745693498545981349452675417702995870658424748715159347785499622423340838029214926393003442504732808842845635345653814501743506999066729553744955183017293410828715234090631606498690856445085462755463217527725388251198372975186259517348842077429531175269094838711759702827187353375204744053546881194929465167795660305966736971262203044617710411529011338539309481630531705667286340978949351922192535870208650315374974934748082667619421108777264939653522575203393726426984430035514400558551573459281224794993088027565)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [233962301555033768375591555938642797657,568964071288992016604238326480333253604829043587507726286630740067537607399198426946979362067384121795924,29856964820278106541585164924265813,281816538654496022417107622021683225942,27748455844689161159221699807061338,253903155380969617552058105838779999579,60277657795733348788507990903084690577785456288904761612493675844709475620007804283142632091133876079981534225757,1922029796976808777469407530100312333362531,26936159168723281982628836965492068,36348613544294680118145767019423077,265861258920425936322660413900134557030,3066859717324985840701709216281415997877546916959108234468045421367514176027957909872822314556847753805445691658636675559567027971431,7358112523893231053284666858286705392796076207142297110009801298151394904558966234994722814060362244257064297,3066938931165964262802019393313531064943661859822500368757815131290089786845055991273813738323366671512997005723484638979632469747050,252563705030939839641123597313348871531,13560215024860265596188939523917749492646130808865761535344,523346077309943452685534624811433050983625050407928606438618710929582337566809314947264182064729589190345033747899763,233962301564954213651421278145123624308,26611551483380846044780974320133494,43242859934308968200162970861479288,204715715834672573900997509266607875449,3248500954916242623680628401531,30506011840787566422932642013619581,233962301555014422905876326294680806782,38633489352893529549342421272000640196967901921026589872046708386866636537008049149093157228591698992432714720639,204715716399240931513455381263373739393,3248480405686282557185776166274,18172920292967542598274927687899862916102616871434137569997572924786247398464166494132119961510502550663143155208745344032342891150026115,26611551483382321892399853842048391,311059554472669970953502654434776851848,265859879706664532434231938141869581706,3644649027093734715106347230604,29856964834787577866451322819487117,408833996801671997473980781262135117946015269343676722284347465797653531358244428542849582825060410115118700785935761,233962301535226727746971428355734250898,3061330624213527457998548125165613242980510522598964045150352509603628954927598650997467103609928104011224067355086375699988581819797,4660951425692827997183616523629003033364788285047186878797437641127565163866216871208336102541508660437296534,186104251956814728986173395150039131543,5124464892984450321182427871365737105003579696887542307924908142282648297120948101964044652401987339853898832855607387544,12457464818379631884300172095346802401603737879774348453275,23079614046728743942870063589856719198068788714462123639749593926732616318959467749836355380339879110008705508332331434514724020304323998,15700944276184561211423935978098666178798724514,233962301564954216012694591572492166564,999812545012223927210835572253728060613262038123259301,4660951429520950776456411530160764818334436555211365738120029834528131431278190303478232127096714823016228262,233962301564954217783582022648610596263,194748527886597060954438363504550474099199276328361,40988032450143244389601782773312845951791112500930532282329316392657691976998652322884334964687771285878883641714089035670954,25962752060549764136460023461881259,1307705524235362103491457352333503247477071118604857828405319833855409,212690515951475500046591039888205587890,134472424053346829530912235396271729664673727686070,3169263123504034410500541162935,38633489352895716800067204283925012699195019542391943041477601599303062307614459102092356604514922505609737774520,302158566973403941327438887565418533445106621899373328807233745100029351273913,233962301555014424824607958922659931578,1400961865891750084465633453931906459156453945992717757,69453621983519533276884561337931305371683232859803188877527623008896106891777364899035756719419532734,289791906470754029510015992413751485887,28559851264039846654222670534550977,134828923390408171220480893456214626137526916720075,44215465025845425411326625676872043411855261148622,6052807543357753550132929570817397928270680487788364921278629094204891,4529336991393796191348389565267380460910743057638120091727930875667477379782737889331519422185595285390400656652523120123,205814607506728485494775201954683350183585997057986422257358900171294950722381722829943027149349109515547018564960810075819693207486562674175]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2651330666927890426729498070761780481481645816878390147696256869864998163147330263042055077791002681953060092143313413844205747327451818894031070394740410151692091222913280855492991451313711948850470225044161858878997649592869682180885777572278960641028443665337866045568209132540476860633006411164856130623975065453589087223873272459679266483989782455499509854651425491709261898224815069975284938786792367584914444592885738699994467932651670147483900653535664530887902670190851857811728483134858392006978943282466590044957557323241097533106439289626025359520346267362542336385499924757003881945736858982469319811074425787754791907687383544541230352851711894602912646878033023463021554472858324928108376280886963524067147772393749332622588187148073163536837036028356083564123602922753081204924206472401924456501470707672452122135111693634488207154763293647027539739372007515465853418126670868163026734477185362601441209730310976533161742754575868400724090925644041328242317750066767420799574891216970958719385176891180608476875735776535227991975934227264516786523019922972777480212459129902624397182342989162718439530903380904695809898540830455403718387792408418025475695939858204331862962172179182371148479557952090620346602068193644021975133961007002951208443951876440150270030338372826932478384468547488007699027929765421369731408932278773364709515689720797171041232395527061348545028624098110103072845273877534435729456798327070883836299073477387608511679516174993622848738277584461130725770758294068798455403180632814435596668656987433936493525749345162230531092416404640125805829896515885153383946845618443819500863830017811136173733870786899931783772936637802063590261692745143502451495485541877253074275380112055356892734926913785408845814221992521904406162268375946176511240850655047303636029624901826660089500706095237702335301702107682344594909180257714143979032943663682672671335021011071016500260253178627507863808715675914662591808001117440692207372139847243999303523168747641537646881961170603323008173978256252513201399336871989985726119594602157639058594586566342147509213693125924095781677165152933042016905665280098260159663547463151155750249277842508454723249568431207740658093668585828283517453504360688828807910205046721361059490109101189816744303484529934370994141016920950152607068518483163631730087888809428261056323552569878977977630310996901484547269211823006211078533896909380451520367425399557562372739615546140113978236056031638372946990341900014138886063703268106305562858510445909061749470060149808706763856889142620298794118955594162630135813225712042687203183635681555997019350456182995851040746748955008534701720371199108332735417156847550986151826093676999387477697752007504570515518800116343383121075237498421289793442373244366751748736567437200566240301803344972519658821308851844001239680762795792975852651393689709643232000454601516038468999392757144607637834315018642642600791463429834806664136439886242867780001715811556033188938916272596501618090840773220898394506527740)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8238815992433418513743222082082706778061957151462376291543877562839372226275462549485231145625674094989125252,41979636580850028591384917302914505466602308486844588383668197067250100227612478345111093945485801572870336387464838890235525,4660951428426991653847438945432730547630644014055319555027422358899068556801058257876102386324773622532646549,2874765256281948949407918106289586020099735,41979616403328617196265071716110793026398418427674088457705548925067388387715823023006671113331868302330143617532477504071320,552897581957250511639207718756548518477628905979489060929816178689061224940300214180835531260349042133868442158212769,38182514128555773948878139951946593017066744265844875208752610283768307816867368233309146175097597631699609560738,8238815992433518654454201327282050421890104248353767632618411714154693980722342150212955429179242854693840554,1595389806252153703421801825166832420255186735115380395,23775039039284600272171848396552009988085753518,30506001937267399876005604162709172,233962301555043439782220548170882262785,67492380610014564464706701931578656618708576295265879964721112965805681607152019041745072896047335383084321318690,1595515863622961441995745121517490086122569814159501212,41944805526716185043048721537017757,67492380610014564464584478777927126158344871117448204231214820318350025840861649797283195395104411128207337695140,1344014819433233987260717282744431035325289622093178795,38182514079275647887520292503831009229287227473329255201522308170048565614255282886401915984137707147473226672044,67492380610014564464584478777927126158344871117448204231214820320176992188511382573785107120796907424065404381172,455211013419606542313815975579710091475811226107934006363514260188807159697393855185947918264889203730032185588932046960077338062811609949184124389827252437138674919423]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 507482716526769555439894165129051880120217200840087097087187407341662393301867969080219072000193566353324767012479283883206655025718332810917322331822176373961506305595129746033931950873371043910659056785428102550110259078279865532360779447991140786781602269038714452966680991447454790114555273049667531463749478270964863407374745935106590760898815174254117699510906157543615647608270278226674082051107001953909355127309184781403641407743622472158393325147414214687434132387165481877714469943427375167711052450659759943060318143133929641967994126371304422704781477529529182103194478918396110316806983655769368336850847023533521157054570850028911547823447844029801858437312477496022514346681235728672144795494120962482592789050533290508919708984769646913209358062550196917863137457639907083074262607502789072659462873865112914594555437192536197470047381787561511190634235924895747815561372737626694766528689947645045850983338021498228339475662784966670494305483683070040276084118832194697929747507540253123352231156715651444997670802433010502493479994549263199900041998057687399841253918246385167506707552689825084710439667835825412700533338578998539525151397171856453686082158472122191789965778025838440925323260295561745003503296800026246156562645077210785998183025426305348811200256895232049575794454397923494296271193124679746569506817014039080474106911466982409705429416213537896288679138210208925239730820333054965013303764284498343699627373858795527063860485658589753032477311058000744160048191490055637010632050432819333907129529334925429888216464155493179127429149957977702152753491612436876466556536586161126691053649324171122277768217501046593118698356237394970219585679978694471492719081045130100795393291518360496014310356522722488611170488795999055492078301285487160080167090815596760049680807110839367305853918400121041325049950437233857359299388554911402951736207617419409102019431652389927855398332315571669078285016418746000895903437680843639169116046185037542351274921106006056302098885033274132214388912572610124217975713323411082147536449500556658525858265729399211709948536398679075933525979826655402822689473300548211761047561718467692217385321875527202277882237937479342953317497253763022451598639221889801480639579105215263769058395342440740765701849629428759839719471969928585801256548586018701575002608766697710701501289673025343321115084766747522071506087742387575927127051467040260455111953815017672512424812679585536776052497705986665414809485938441364972011244759112012098499635457934112812965641786235618289823744460420626721912708181615129953512414557980963816640568950239609172348348664983207507792891190029775701328669617661712220642298446902075268876937262049183147679701541731226693699201867524813357461001341587521886709407794106054759960025293800878904213533386469318733505192749713254374508717264587910287458996)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [26611551472500956390102677898504320,7358112523893231053284666858286705392796076200559274544447315260609304448021850988437202974654928545340565649,898207095201810431309163434849451341894052271178660553108362427656340647859981069650195876863568544639122,3644649025912854795834472442003,5278669425574825219746456316052,29857420399139886651762124353087637,3307929335227231365467203905686,1366734840804053956537292051786639048026263,3248500958310695756813893380248,28559851227771186676115851883587737,28559851264039846546127481236924570,36348613544294680100126970463430811,28559851264043978941092154455795868,28559851264042208053661078337366173,28559851264043388645290591843035294,45191318283739038639238790670100639,2069129481395296976457563914099343244437664,20991059122413396394878381929023958075172798865751529006703242933008354006520586596459807548961585546564386947482697657854113,265859798557219077198984157954478450851,5308433183386240469683058157735,45615424234137910638041124581819149104729916585902638894932962732057660998602335157602291155794815307650872773810996574791848,5120215518397971807012783368361,181246186805370930926867942350519935085506869864618,195846304571209691234776208689040940844425784273067,194385427414638031679541371719454257294722452236460,41216391921714895419078755432704173,265862475864986437616253342092771207347,1921986594145951935965295767297415696197826,2009098880077712182611919666799948358330565,81849756760440198737547447739416320406693246773449,4991683760158784831758849026250,281816538773349146078086672142931601611,4991683760158766779976407328984,41979636580850028683124861942750965068159954588947199651139448235831262526527610675268611313754892948709579414975620254378204,38182514128555773948878155369027630123334705116160800944786888363741557748366988247731549000846345779146913851810,122767925149700321461904377968351643950670319072341565660804842385188955691628583672626078626921687542,37159741609703309695206128017844728,41979636580850028683124861942517365931035144298928066015530796633981345177116031920588008989025193895671078511869866352421369,42269779647145509667787327188380154,38633489352895717267326606024502428843009535257961616931231567789323526068812868310282331594773030231904436201979,41979636580850028444601005879783654157362923148955789462243967841857596925346912334427037050931898753311646994348838209300988,189062928157698145793423312151258394748288596938132805343831206761767248282812623423962291656830287369243310299185447727644419506360406878719]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 41930167797487218547484959946092181330081978891632553782620555805879331719248074361512265833332149108933214833514032499707574503885756953308710013570154496186482552199576075387423565513123953432757777570334876610179004460580623327580494407335748093743109372748529198235807589196197829695290773734059933329071956892378503296876268025002817176658680847898826942336683760066754896465233805864109608700710488955070721645301936375422096474496346437738675394297273000558908377392299282752767437657133300799634527288049078538990488444216685612295310104260734456364490748812615844094498412679778703841696766839413269579892174260255944754382791319750489414725031073837022091655583065448072426166262106996835548994368162346855111840054014600365303606908027948472514310756786536102479125640145202819386533050565562839277006475875306180772896736531548762779106634365022652382037766562072561156750346020306440814339102474868214775868100160916651355668323611424932864372762805893527403469629730816760979213064161872215337627242905381133304745635644745587728718019208583885252225117761545293969008929877085223990502496669674383383144795516053503315474084496204560630541839232418828175590526916682359809372632125493180447878283878765164169263761285345719732876243325293997965402226297183251636956929232811680679371201288074120220991892962543240431250529707105386428650885689700236483948143393915681532778781601423044093585671624422097238161902992578010440835156903777136734091322933933197917830192959213398147600156934805106619149296930962609850311789292046338526546156690115068255288075074801921024200715246411417621675589349626623137826077796775605194399609167436464031483823668272484381523439065365472781059889859355114229447111293238716042125974870812991910706406909727744910929661177314920820874011444518497100509046615739922444781483880747542951171270990105769585233077529345076389408322951148138715096853035674786279166116527790147520803904971941725003745047928881584804943160803668312107397321384276920253690355380796804981003795694390791726461549026990932910904924832957591074265720563556659749407749855712576735856085650765264999227680034971309259175932898393584975335224858512907102940143919335566238496556839691055948544137796343728424244353828624783618146704899964714185343400443244643240979425231236082291579461132179817610517111589383134599093565661613883863570194000746796055527655150723847445144449216266809981104386088526400181425995789264016540892956713441833240948018276163800816055849760179847620157512477100704440341543226628153927271821100686555179168613460930919371274330870907936894385668658111938290648516644443691628443238168785443198921708080102929073893250526107139386603438613471554178513079252740344463468116510569803095388522049335218897964927509409376253417394351775251936271299751356449189646445886511662411546815033185908793055761311060582950199172700427478241166684656272421794087587374221256017624536002078458917660611091659553947254033871291079923893670511133)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1916619174420104947247400488944913374554626,13070103765463135331502226938910752933639117512372444572164,366247485175121736795920089244238508385440780953554950660234579161225014810545632902938463922913804517037774883990683357309676038,253903155390880393487528398829653043719,30506011840787271275027462660729352,62275715339868768977339414839420044496422758440246152309877258,26287161677905389708484789324065308,45615424231674233048614062922359731891759644061219917739175984367768943021273301669071200953614984609517603476731490849630749,1595471651815824086181754016966977393485680878293199393,374358476617922686910280823695318800124684538455952021437630175003577502335122574148745599611625059998239744067982602260168420001,43893620448823244052956347889724150,2582562669242246015755757526340679429856065280912745777058659225675060819611484583703967403211747161940248874820260965132,2562385144524194609876345680361151498001810918088141619763107366335491191059121791427412047046460274928624075933116115725,315254232085235109345185253062777624780560363304929661481256742966675179959457793383592629647595263511171312340019982,2582562669242246015755757593106571585205926717013560376775923507270184440757936851488713595895172993881533758286424288015,2582562669242246015755757593106570590195181244447321660364437832297988890406211134554106771250948642983372756687293360912,312791456391266514116735370125077779059866027195444163238217722352557773475499682970999337088893159498584757291297553,2582562669543299824812788263218919418926121285139799885990725399624806653743105778653109732921897210450103998696097164050,38483182627592176433738434211643422558512928151172518501854070212334525339580985986426633809222511879320439466771,315254232121984841896092317285973658187892338439057640069101060432095730468796269905280668945133468976026892640561940,315254232121984841896092317288957597606351058291989933557981985472698467373580356209923452806492425958102092893760277,2582562669242649678239881768884508277305434569029094446012806160272743273221016955883736766799869561304712461502684179222,38182514079275646952932260634007158699993802861857408192165817542660910671692678037532535591815049934309003733783,38483182627592176433738430232996763588168550728616174326182806108278257860766878314213651161962190064882884389656,38182550829014212899740331122774297573243914300640816870022680894137211502689114375989017662921040006015629765401,315254232085284384550766817494763712714073685572223716472327606952512842004965575892315028417197658779368712856251162,40989747229147150318490307924401490542571133187258192837699026920982908516119395779291749693243816610130817804483052206926619,315254232085235109345185244913638648010976270458173938166509318836883771171189645509411886887592930195886644635216668,2817270706519665712182550291726862193651929158779430269997325048661872547447902564651734806063291394218325650766305938149133575629597,2817270706519665712182099114672402385087885088820323801300560296992675916020359304554317106618400203867134278695653553619895494748958,719027515827586094464568052403975799644320630194586965426114663896104561628433842738099304377204921707363,40988032450143244389588342937727886559685279750766202435408506318470234350057414213620635275379019930749086409501799537027940,373681555305881473697714590097347842257314630417999252076550867862594024528554046820490109071934535927429812852106937122747951974,28559851261621994870869425868549047,719027515827586094464568052403975799644320630194586965426114663896102565514760756437400516972979081554941,5890273409659585285853741485293369750686274602554056420770731326636894013378000774725924915451781629511576575]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 65056568434658627119694413118733193766568888236082460582579155927003288225645735832205485443330525574187568138473562589192323138859410915790935439530103890244798414025382356490715783328731409790100256662694693703948009048778622200900738400574262414780711302948491434116382510116432170434744809254823535329695016083293265319821000245384551281659769152951937593607611075626263722844151831062021690918828351160693321583962358027585319054702454762754887141301281466465009674555813539412751364437867725817422724237038218752240876794325503429936847239858670219040477973992298048936063480312424941714682578491386542068121940588195119398451900816690247329999270998257445824330732869557937419143429510177545791639897575615727054565150988221812831632486515216966123244082473201854184382210588795741701516241211034976597288177327750886814401533002921676663961036819104900242875743843088531140506287294690115241781816591004663698574195077515212445313969356200528662858294750834474071501471222907597388706974332700724998503209076775312890770528597549735275971469430353076615517385521038254330635585510826045356334555267695649115955082470657380121122609329305779286414249968523195526366418890575628701836199024072164201524301978973965692768744401822219981962113210968445228439321112606037455830414823955336853486651887269915600891041313239047027754698196922827045376907406252509899407071404428357839163177846157285436005148262285312037620346828241363653321606763303929668762537444001830868140677726887114062314604312607411399610682483274357554849368050167261678162796041042698781073414285743087907788692980773669237757698067543573873483714567929272875090984629091197457191910229808771359205937573332442078557514131007518852324906570050426571558549945741816643438095237541724782553002780431299291399855383663678287652635438074567364671009357857091646925770288199428631752255357761046389445754238624770211538796590832130990550699210241426468998525066227349928935917341241206237781584863928821179548745787216558707571820439667430467053534202619461757437733790762386891868182299148341525916289094774305081887792670286377455474123001384853546380495854765697054140613664646148896609995325834619533407557785920326279660674949392895525429636350613318103673512743152952866654866422904417193714736082198330513419838249344620538915068784670814497562689735805531645108622827687600436247883655145157235212965576433174932412644504817044958317957025883153510545826673259843488686018289451078548312616528443560036399337669895251404887871137678126460034116273640137200409011850840873343824928030893799616175411243332805972676724988382910688252690696070503322360422514320514432031416247185362574072448033276883213254258841574515800608519914740187696183564159217030579357127247259375540850922430846362250672881689043198315242344841696535072660243393398464852352252103256936127061409603147897830770758488613191050196930520299451561286997101088592897288695504220551942990709425851491745430622037027639736615160516125682384666854858200402)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [87771913553172130671944342334469702105019608178050166677992512682629707704438568901049867794552826881,2177966007916210485009332278658670852058114,186104251956814728986173456724032465924,281815159004974888111431009471082802194,3061199301231065208406914174887428293872329147358514082291651549566344234600290478713682445632006882018962298009340534154466007559370,5003421929948979708330427592696055862414387278725746994651762916216815153704216536927897445884176011045119578559379254475,41649088418933492823397158350245163660846956647984068816208441277165793706879114120625861130846268845374592427660372812606668,43567457716127400073773138435026125,6459061066425123020733225067328287312003822719867790188569347126545039278645628068782145814588469520480972084,38182514128550852534496689635305659763467535213219004857948258195722582526383774683434226930116898596322707352885,233962301564951795799764034488533232950,89959164277955142596316844561587323470372777608943379114418283289039660703637944824273380971575881018,233962301564954213651295157563810950459,367550364733101961323340660517142539580,360820050377071305521206000866572258144680064710948749724939488079783126637054422061924700702046382295202226394247955173234289981,402582038136814802204470592,990986668269310611003662949691455655685446,312791155337426096830383908004861692419886388000465739594554899455947874212827571936995652469116931456849624395001161,195846616803424530073866037025320843347672884653386,16764126765198056332394493597286633340879402839153248838249740655734571234030598380812542758877288600961170497693073972755882738224049488,360820050377071305521206000866572258144680064710948749724939488079783126637054423523649345484934606730302416293257458444226637141,4660951425692827980883847389589842954668101635801949256270021466169280004375649989415895783614968364678622550,38182514119591873565866954232614966958617404223443486897049595626057644240366207897787957763184515564102496660823,35122633420207622951417942052596903465632758678262423133389508870037669816339258224855842635503963704704419281527790167502169,69453588510942875629080341505186367272425582264464723218162486725376650830671409388183151694586162610,171958756209760191904382753602607567762319145000313483633628011177915787296409707399406248037289098197441132297001763675194895795,63885019202873956626648089374721901608182529317511636419627104043135567319991738315666389866169354823407881006519,2562385144524194585234778514272653105583273416247784248611229429099514361426247756046412133403636957847953539366104706493,5376637732640971325653880847492400678167940150364469732679575368359467454156071029560827006086717835705003642191939218878,312791155337426096830383908004861692419886388110947632301124810410467146552197410733426652339614545558632833176677823,5070913132336810586925625683392,38633489352894623174704826703013445922107441082412214567745677805857071748047342458584109925019227099955741175233,4952060006904763897976054525378,38182514128555774482887142035668758146260806041884015479458568868284404623456098891086352558559530442991666834883,38182514119592420478717357085868078890338731910627586880952225719295499871799380842590103641727640632259134991812,38182514119596248167485727356735730769236187748016954927456288841059244970360598260338702549593281780318925336005,312791155337426096830383908004861692419886388000465739594554899455947874212805791871670718730081466126263401614257606,312791155337426096830383908004861692419886388000465739594554899455947874212805790542442722945165593222456341333913031,38182514079275647887544752353113757047086777831120943410254440258423323334280228817318466735735894273367342165448,38182514079275647887544736935547023062322448821590167739454925790772556849262916571794168559734867187947427442121,38182514079275647887520292503831009231096810245869817904449722762396578659649804770802661252114605487641491254730,38182514079275647887393991797146220864006054049504622393280129689892388224356644562256493450475026045955261705675,41979636580850028591405075826180380643212674758319303362676228426063674304094733217989758341625925292763481543578202610445772,4660951425692827980886334066480294769932912013275867948705489579498480463342212348419499385440789944219053517,312791155594304672539232312901951484848937204185583156018124578651352444716518050356668928650167216652950395022323150,568963797081644055554932310053970902637534634462244159438688648511828799176725119103652687786722233265615,38182514128555774015639977927969677622349807817294490410116954602766611197540747179975787544044410125468710317520,4660951430067429697453099394864550702150801862334748352752402073889665615225411315435169286751569125467860433,4660951427880178972670087470492048475033180496981578921859189637463895008815458316235793363528055948444806610,568963797615653039237634019618177150630964360115990799340494590602831605177296061302408890375366733049299,4660951428427258664470033039534438860347308074031199688157099970916185283022969359512113520467770016939486676,4660951428427058415685415454214214327062354678520455684608129034719002747872236026412821585416205364243836373,312791155337426096830383908004861692419886388000465739594554899455947874212805791873536749946935322149478093081914838,312791155337426096830383908004861692419886388000465731366630157635549422712014661557074591771226651889942956230159831,2582562669242246015755757492965881993591845243489979438000222845037933595709736630001773478069408120373322308317962415576,5124464892984358612595035245249102462174087679037637163992074663278708768666285632764582406860529811961169703154944683481,341189497622158576710943570598282265170837298360809059368330625482446374216405624534109573657777108877521885352889873173579935194,312791155337426096830383908004861692419886388000465731366629936935234334492593177651722059375049433604700043965738459,610769278558242982471015772315574399450443994868651128433139954597261640152292804745224602787510177808218593092021724,20991059103942202042241064750086774655415986507776298604676067236732119131396186849017462566783871248281849218276826726641117,1408686130622419100713277869528767348548958301976133857095284837754293071850228593891039523277810035393913894677540158322649006714334,5366550819054694338975537413226763913033839737111230578357264981977125642492447494180830290305971218393297116400961301983,5295942423950755432227133373367306557095136844338556497928301640196717309077924492765175925177217449564971639042331487712,661253098997324129927643381903680143884807349045095989998480764258472056933298317612352267603080664222654541934472673,651402597448225510124573621878644240433537414227479628331493690907410626490424014959498701039359435312452884936895970,646477346673676200223038741866126288707902446818671447498000154231879911268986863633071917757498820857352056438107619,636626845124577580419968981841090385256632512001055085831013080880818480826112560980218351193777591947150399440530916,641552095899126890321503861853608336982267479409863266664506617556349196047549712306645134475638206402251227939319269,43962784309696056024887602489153649975573215126415201118879942275238348119914678863034330084192264783763893398192932979322342,46276480200464180960730147523537259374030252536796099986644676888970265708440728309741417269037110399710328536456757852089831,2562385144524194585234504974375826984303709290499815311800292975704993824209847095510282001243212477989317193004233108968,315254232085235109345185228617350715888630899284761835965749012687991443662323278111782249966906698004901846327602665,315254232085235109345185253061782431902463934506110096878286945305612167653558285745467642219482295164942320528371178,79967838809709166571133396226566492215303178684580781733058657080116409108157157505903510857022212836739311054315,20991059103942202042241064750086774655415986507776298604676067236732119131396186849017462566783871248281849218276826726641132,2562385144524194585234504974375826984303709290499815311800292975704993824209847095510282001243212477989317193004233108973,2562385144524194585234504974375826984303709291404883003810814446882546864555467384263686741372066519541265429966891363822,41979636580850028683145020465783241104661510443541179087573068270729405978029717313468866701162494635067462345149117156666863,568963797081644039640588744940798353665302693763977276224091822996701841081877858522548783385654216207856,41979636580850028591405075826180376569140722089347130825784851607307352201157945886117257069345026584000882016904790243651057,204317183291587639602919455634839046605766096416322934077015579989314874306979028846755303295795243242053358241345790629219201642663212330482,171958756179494519130038802432710857977167761471688595070514959793117167587027745029975775437226350772461837691237706324873686515,38182514079275646585740223145124718312974412597713102977850939874993592354707065131648472995808493986398198672884,568963797615653039237634019618177150630964360115990799340494590602831605177296061302408890375366733049333,80118145535006691897718322984761009785055222367710914204710354929558269251936177525137388222805181856391639444982,171958756179494519130038802432710857977167761471688595070514959793117167587033731340682282814250085069754145565221639222101913079,655096535529137492550724781888032704227763639784085767252443894851756751812634784854427731725789920798823304390618616,655096535529137492550724781888032704227763639784085763957216518800313623949274004769918575040555605835786320739413497,5003421929948979721770263177655447968247137443055593915461837103674442094942325800627586754635531140842351790848877899258,341189497622158576711200442443273119923489355371444271142393876020454842605906406238922489550084283983469551617937926079742324219,2562385144524194585234504974375826984303709290499815271355432443373439669624958796683138425944165984708972031903851982332,38182514079275646585740223145124718312974412597713101973465568473539347472240378131313727950317933255934634733053,38182514079275646585740223145124718312974412597716397803443437398891160368731117119067245898713979510977311387134,4660951425692827952360867083145107215939259350306775143245310844075226411896064492628816392231131593465507327]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 565805354045137103986569481107385580714050670418519395158469112812597753085728414744128058040071815103867229715741798015698930711090191165455421638293837601438095442392652361975905547113881706023934928160115394176252623314251100938060680162820647605269001979569820795671749108428176203076764893024952941094699769222592025656386503356996053755876930967029042848699916429959741488646886742409788775731151964982197366516912046667470111622724224005513862711055539890037407613580760655611911392062921671151664879087466633572272598882202487723012451381906700666911141268645021056773725336978565103606249917218285343611682074300810064534676534511099248643692012530901522860723426239578855126205239749232180604735812851656727109661981624146382926648460628444243542587429685677119919762998421355683347131918302434151343504922177731707638720713961760997249375217662668727508422168732227838899328143131284559260987806357268485418530010951256800564426462943047227854470110410335664068128812494693831126739284627931491637063588624159775184578481811223682408591166929371102371949597052164492344974092371352453365919115127429616328113722835240255940167807270091718348021034312484937720702119733566838901195676185806364976462280527404781802117909402936681670231891292298000845294871883892282288601373408728951501473335673534112173390416187364911170219778616224511302312806647290334926372030466029414849883271249065005112908564359229405447269659292496133764647748058960748727883035691696672726465016329596491500890277459756837117489920343159131468859654396972237391406971447981452673913818120156582884834242281469455604121269511181999900190022785514760171729528645317848274634784322651569028013196556996015566417876409699285269260467850883087210433462938358412818697955199748280048572635885187765196454089094703312626480198459741182463699777617768290132064720742589946849534521872473099075304306928770618284438631854674735428918760261295261456237392486604963448052335310335448257758672358187413672943456189631948794856253230727827147589945183927888577551889934498271603057575116895170195758829748500087654758145676622601602213504037173295009979421314169337548974647418835339000333358772433866113711253513892790418972685964265786762572167383128686516147299814245068638793766813374189695377945322345415677095060238228434814150425673201965388829012610263606043163179758010804515089786672631971531106070980262565452913691247609493113948593670963242598725125558391410834475187019575016836990830345437888480203836304728847814320483787755994653773319297757703036202803504212666603038160276226388499425594274187052781993409903915084857145260030822079106011260612205741588678385652519122400486092686717060281912455141780882774163169545994687238318400898113375063467054929076799339257425593267205095644336629186378237744053632142063192402282917317794748400868968058142972476169696268733975296819143314986693076112519834333483392618233264229463871368519628415744028358534675621893435964824352806204673734262323744357736951389198840192942587789429200715770707928710088458603818881307942307064163267439129984590295858279668514292228450333041427917085570259117546755960696774112820369000334557802873128675308470044735490902800454092230848023277557)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [79516918633816590591378615951982939506047047635190384317809288440846023741506837763610681279218681068415464091136,287712548676620132466392859952974509737238859053964884185729158928659344080004653717430632346465824043813790747075335784876846593,568963797348654659747520259318799437359770345790652734045912994359451404199518595579828821622496472182274,3061200655156321280779615250733410241172121037647129050701887508599525654212492497673496266184268168787163249540793700006009765998083,568963797081644037153426157610486720695710369910495012603187091254284195188210318256092636044425210998276,41979636580850028591405075826180225821017835493053300583413278081097998469917271144423537017389949172413726978356642003922437,38182514079275646585740223145124718312974412597713101973465568473539347461348019157545430727616350780859978198534,312791155337426096830383908004861692419886388000492730810227767887164905674712500028806472978952128525533981169528327,362850814313194949217186284692848930779032923897015021629809014469511466244175019288968253170485752402565519401459196921047526920,379096925802206263917462104602668034367329571265896725949215573761223626405834397763167925231668085723218809581072177217474244105,655096535529137492550724781888032704227763639784085767252443894851756751812634784854427731725789920798823304390618635,171958756179494519130038802432710857977167761471688595070514959793117167587003797960005068538402775432007939994024581670092516876,45284896247279709976050494914614248206660290814045431628821680571169193537852801803883555389923936370606647560375405094481421,171958756179494519130038802432710857977167761471688597784723456466741734669738536193394525423078577108488080958182836943510941198,5295942423950755432227133373367306557095136844338556524903059455472937704002295903904402923855718451559787414093173992975,20991059103942202042241064750086774655415986507774487034268000056975309407929990632735013711169696343864987628832514843454992,312791155337426096830383908004861692419886388000465767568935892005378714920688367752199129806975850241322608511528465,312791155337426096830383908004861692419886388000465767568935892005378349545279035026469578885767671170567694528392722,360820050377071305521206000866572258144680064710948749722509978987795347243796907744494861080825784791880745179228105117926534675,312791155337426096830383908004861692419886388110947632301124810410467146552159297114489513554332838246889884716477972,467937006096263716292399341412350538653634878249374895579689967057240109988945735996653659225549107259173662409993749,2933674095338252765454455742221566464435064681354299963016047393736567809353799236081224095012036952095568751566303878230821660896790,171958756179494519130038802432710857977167761471688595070515000242911401228261763110714471985471412378784370082047066073748057623,24168796268959551529865729890145679534607124201155799143578266458017577614347402254292042875600980604198446609551509760691448002539269656,44045416305794837099756591902657746355551765711785736050178484578893628966104794720514127601748725002178598658292511448083993,38182514079275646585740223145124718312974412597713102977850939874628261579535166757743389641232190359307676659227,104211139471800262686424104271131509707057338534543705111731373213384164044450850756751362211374213141562009297479586165730949568503243451932,38182514079275646585740223145124718312974412597713102977850939873897466148490282495925233322609516114940115660317,4660951425692827952360867083145107215939259350306775265850944808914577263837775009078257446177642635788922399,11539956782058857273043172307179662119313066409787989776938258846721822080239960298993059272419220714741112496750845059327853732900744736,5659071313056726952657340169241484524045039804362102020866311387109116208001615064651413636329179906145275325144356728354,4660951425692827952360867083145107215939259350306775486530302693245728271839769641866687175133938612458073635,312791155337426096830383908004861692419886388110947632301124810410467146552164738309290259103831792522247254782881316,41979636580850028591405075826180380645699290940368236573453139666797778504597013971976496928828245177229279028640869488111141,312791155337426096830383908004861692419886388000465739594554899455947874212805790542442722945165593222456341065477670,3061199301065781015292848722166701514299092729684664456023196692963210593794954557975101749561286449234011094867752336241911748734503,44045416305794837099756591902657746355551765711785736050407652353489151200812307380606028608868107912995442418622550163697192,6110449276794632150968380291242370097002744841514211408649539855218016812801414658309906816141203508044082729,362850814313194949217186284692848930779032923897015021630582063990118973684389971427624801931864220846793232702112200681188339242,2046402193017340860887999706700028483994067729388824321075407794889474027591625778904126853758814566502828328477223211569159002500651,5376637732640971325653880847492400678167940153983414287071286917281320862688548408799499314505182777028290879043819122221,45615424231672880031207812493475734569047166960179118305262133085677281265038879948810178259430184877810218316325532156931830,30506001937269170763403694930833165,898207095201810431309163434849451341894052269973358931220038244351866614950931885761949159456604623581176,315254232085235109345185228617350715888626375824897795804715845328437954526437570578518575191872197723730409846583289,1219656419164699812111396072224004257525759]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 196836963278434475152819375651777390723284616788348233563520436752947621017812153815581306769351090548478472370128863784869911953040202538210961044216092251398331236207403035109624411967128508500735164119202082252036134782341565636633885536233278180379345215972674497275438839133683918016368140052583886062505911539576771544214907858814810353238246195247075717393957950350218247369705482733515439191946807004100207132233050088695175764240492423276690975230090536239445044195337820601555511000387559521164070071863281418282419620839487694203242222641631591586069197679479412890375055542131824546829787066289835632055131773812911667558463366081978831524443954945820741597148466465225840829208269474986710193618792530228579429308816243476167297576206498013913925231574517190650413905672487901074879954220629078243657580376370779868008202032910594872513596011076951030747522467195325105527984775421814949171401092371925989302034646411611633935304689215728988459916538565903578234647313498361400475245326485515550286897593479007825154642399722032973425402667196724397724974792116884851463711908664918193225787533441019967176225493364341065925098066064143836329011287823595647140337334310032246081921173035741837743407998026827748441351458315568330227344565922782799156962972203800038333856331123702440581468623163364842762083971523875261969607193832074772972787865784075006348336756302455029064086043082597969336910165452165330592732482518860180628995377906219750980833550909017436487985675587898813454048811150677731054421861280079595834504126350894900647473707064974135560154936705163886743664592669174767402539296496854823734588224874019791332023749361374334015680508834651966253690058829797076529924820798953729423045820381888058377504113013744402640244414335309416819782599505066241329289059037733223262771913027576521331109878837905664579632642764111567512693327133238145612262725621450412555526320904974280030423682143547904587803707134439489898343816044203194377333710451931723595136838400514411313169646028733986715275168133863170702785524628317068747456765910260680142020621713312800560116388631505606290635051061301366550824525727709880130534403950983811116931176748149919375109017938091981645281852919080139705819272751599915882530584019556430404357013519964102961929509020189976340187001780704052514849280178304195946221744742195687081094147209822350475231071159340429750200388321160899339153502280801700827689837673391039789357997956625038946615341615933326943220484216573090775947479599018585620061627981084923655651331062889895842193727489449278322020471065445225659952047517290293000056686925982896026831382249181897733878282111952293581251440721858430089043436603196156350485364818998619567638966107065437149811839819807162356090877237927208734422340922149716603946828732033749940269064058853212442395055220465420116656161652960531220401792984010681796684960231100214865195132894579218758311480590208494030702545619208147926504500365326353439001719582085072310051828430382767457338866821294)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4660951425692827952360867083145107215939259350306775265850944808557754451625543568782855125827831035110469633,38182514079275646585740223145124718312974412597713102977850939874993636988867892487294310849411261114221391360003,29207858387112193772855639057641477,38182514079275646585740223145124718312974412597713101973465592421340425885959719665680292830647014627432456105991,346274034869416018297620851700554674184,42593822826992114746585663704051723,4408294028358472351208268420866004281759531042363607323639248286434887207330110513394252004531851524493431131838848544781,312791155337426103939249165254033343703067907741321416188977808011241124765522911143661077114653989804405703602974735,312791155337426103939249165254033343703067907741321419480790391675782704213232257304532668381386822568456826717843473,312791155337426096830484048700421306806973350452433014838498784975299161675311440830930350468226421934940885585342482,38182514110632894597029436683214734824647219092635171817061892232369777003026799241217721454845539339424357265427,4660951425692828058291214004603440259960742620669819610948745066139723209380644432565649719248806148269256724,1952185577370334541832490699749557261582854251186062960317945270265195629218410977343693666413411644080115052090895693977850434662423,38182514079275646585748373279172978831413077177520403736757049084711253214673791066561743666338156848115276165145,312791155337426103939249165254033343703067907741321416188776940755708750981080165882118431789338714430182854498562074,20991059118718406056758816624294812757987951397480913802146914600156889152708390663326519586294164149683634984355920944934939,4287251065323056764399899212582893877112406116314337751216490162649329529555560040578882198120460636237305117562221211676,20991059118718406056758819085152130998560793715930676698414185720580424044562445643174004516772390263780999454801240816463901,3551002416366300982774362842285403462321291480409526006864440962709188130150493173882969078215100523685647988626760511518,312791155594304672538865157533100805011691621472545071141216370650572675391041173527889163500111036592542954591203360,38182514079275646585740223145124718312974412597713104785778845299226008639455971305879791247483246426740370812962,74707103424295780140660959689758377273981649869397478898119271573803367870311958559783598737209894991409742721059,131005322204233515099634377125114908861469973654920998085948227914169005488696201740345152342348995500130262296063832683836143147524705857573,38182514079275646585740223145124718312974412597713104785656239663069006002917375243498850924094453414463447085344,9119519460973605974201777791575586659695997322152931032821409203896201598202335115741312714123423804416962851,55542727266718503123008313799914529607812236030311,9119519460974073233608988985300641009329455562789620404263670074593947341882748448581265531039046878909018525,15745153735369466129841727775697792530827555232,312791155337426096830383908004861692419886388000465731366630157635549422712003757234805393273607281727752636331045281,2582562669242502894328458404340358257530568563068630444247590019051916595185548947687635707601040574249716162841970586019,2562385146628543877438383370519311928704001225357332824305218724246262437620252590818262751483900651397875906524160831908,9119519460973605974201777305878708163327838107302996267585021526379648078514963945953954945581642617303708071,612000591251831030912661741218937249955136782529364504471445148513294963870250616183717572107702183312570093018395074,5013511306611747614246032015250089622363794013235684608252201982254320110385659538084034556389788505857428328955315859956,74707103424295780140660959689758377273981649775026145424056511310610397005810806660898801495550459301991614099959,109057736951977723241748868793776937785143633091660005237772661582876427828281422785683418491257963593656872238623177939057191147890380078816434088686079]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 754724412296799064501633489871918989115474268083053070181246977252498895226181474500849357010690098005895875384497300887718725195331783931948685435004231121039259682870514378591631082510272200474368676240241823710561652517177689888351065620636471513148201883891823652345177704693479681690530562850002622848715642901815782626326469612180394041622181145099500894861088244568127563635831019904184941479589953407046138700890341747259245346871289576500979984816851043005220935772442310324981218832511652951294743309549781571831223439950374875344322109960710582270387494760322327216729286789303749659744602632664361217848142611859444019582676853385201398161844469806852496082100416672020382410430843896781885908536276365983135405627865792162106258349986866100565004485642724540344922270696453943308979432008691671096459791315535670009947617606206176322437430185765230756345235775581426576322565474564307664287225319821710937897296556874427002176053801656293167952716178517006111530630566647958170868064695128543203912184063335667247695822028407214401703907342389658208536037046248694976954065311242862141708927985633763952607917872930962879111388408154212392335040076122116606743581116402511394451444830386754853656191842829111598197129976983315278664850789410729281583518389859950887464433065991282950616414518630055492606584347558693757946890873378719794080094274008175989418167655589912569658705557719644269734749318673320020417472227063235046477817809069745491919260825501333893644206336237376959240533234959976070903772654603385141140308390203533429890890976710528279891960773973758534232684063936884360022987369106354841810243875628620385888867673062223102080729233159787638701697295486247126920809765768941552313618630287458845135397128441307673957645398277011081129194588627624223909632527974526613158112331672211556350861981255792745955787897222959128802896299630652235012791875324365677629340505052825535971460440523656649996118583468008940332111835320560337204138367525326492662893748418536069530866097531283337866960913377897274299725335832644434770319734115629695523071194886788780366849188791969653976421824722286455803851641377783323786599545982129076698596634536370542547099291405931103603747487358963281837349198585774577889757353676779846585574458226654782640987120850319206229316229376729589197764290340203185341097289385209049994030937765604602529367662527651701919800357603604460407651529905213034656186354733675049927261542460386807287190899940369015865412477658213362578428169593918811188276893134168016778833405811705080370446983577178187045586569070305103682669879080668849133931973902087038531157195931647274684797515334878307417226922555091453762979270764226262669672802543708195970996278024489737753697928495717995977764413843695673601625130755587267388575475276291765467130584491850021705805648546345045466021090766482608926620773100403300385890819114454684907795560614175467681062)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [186104251986525289781412555755427705535,135891429498398393008139391331057372142789335657700840279359466023648673686824839211967157689060012736,3550906373525093615449428193933282967423451513707874299770863929534010739614324634108607199228142229591894973490036585156,312791155337426096830383908004861692419886388000492730810227767887164905674712499364192475086494192073630451029357253,20991059103942202042241064750086774655415986515188801788397633902292982156618834451278024547737388669721006733050954043732680,15745153735370926483165619799890099252045656779,20991059107636742175827972851880806611611223754921079545120606833241673253955896664423079757884442924705497829413908908192460,29857420399141067405472844320518862,4660951425692827993106062822637939297900541502625926104931069075686022804837311832626257382392561648447632080,233962301257902770176578692055728698065,75909557226681998260388442056742845430686107000425780325583867486136282025023591116320366287560502014078712132314,568963797081644042127204926989732447906197765035113142656733014703941814740348562993145334221877352182493,29089831972394299646356556114593091215013794134220815615870380138973997100539041809308118029846700521731491463795598472360688,15577653234929713199536579652268925,1073205275310594129800110471845672049110787668879618376812946936244424967285881789348456963795788254695766267471942815374566622354635277954298811,4660951431708335000429168693605325243920308344088766631968739739114583759602904687070598463176315264858960889,1536612898607459759194243287889673277475972735537856668164996284635693851348471644011142140922902208775830463363700710490186603576074460213654527]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 569106013991072499302979099679700495668408158673332715795183122597226404206843379669841750754174311918500155378771241607670060167540583023901621747613849194875425748366423456277751614531987122385332020922614833857865167913912733527370035436911717006203607399122172432045199831262868116743201349955153206142567560008762251252323543684180528026290778655941462581965574310625817225723820717075725190076611431216634090680295658585504582520744411933288041360336227918676288490250749353999359125850837350710553880079511941010091265867849425350089363372373410998988602707796201035008512264415156858326786234627323896210437687443560116925980499596110964772445514200256781350614125412323170316402874281523027860276558929122833343200062493591330026918299704677583710641165990385438593948751865574377866355385203504412634826026029471289319598548756690479561337105879076664639465637416643299394460349097767563252496725957785976639479945493521454998764805420415813146424333405360357821970161300983516024445189255853787011799171289059544656831302760437177290685921283019128703106808693862019764224552742283926026842619152880643638513937978046091110129457539226187724110656554537134613060581325544921015897883470355913162888315778330723969108124247255758138235414370376020936553513914848180144275562187454766881229840160717662023187150188981862071915826642004197399165652558332416431389904996968431494344094567233405400367517016007422333200033950982592082246999667229648262114989323080185537624871034188274941501234535941541023390675769140892057171973378908733502318826250944278183852156661815663088284997216756354684909267925828613678510792365780761992476733731940397804527757735203148502336312684206793152168160162468168476477228272456341364074647314452050715847047482533209136032932865371242637195932841571234713607194529047382380018839962977562819034891508947988413929130037760448395535749134126468318186334991181700060981253840305411225365946437033698887389248026633166014747250280442327009128976576247601473262285598033471772260614722571939073186953703719269360583021712304560836285697757214882410091942265456120225181403475979680958890074095077750909699750357579450795098029078510513067882847877925306588622610102655994896879217664814406254472944228981280523334775608270137888921585831921549012461659593652449644534905549760243095390157267089565553680396120607140332949871307919238496581839786864198306400064560682660105689747369407117790389055821031444269501488854936721314235474538051990862504035546943522820351273194384695661615642953979141453994455599843427523093932103010121067463266064908430497932630945171090225533462732204820400554788733090277136170497316576203307699611380370050241037535190383734661365144611800053309593506088459938587666319231325395606740347269341257942317184246219437914419521901)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [568963797815958862357076234303395597449791689156701396245469682287554329478624320453707917713816227525911,20991059121181783032739761901331730393933200711497083662009018529127026090337990743044633030945745936119448918623391498482972,7798464258163792042921156149606638931430634129028690476987816978654701107216767111857999401243900342461117847,4287251065323313642968499462741142506335946063304481516965036034012724230120568635726527840583105524442149269195754419640,35122159335269068189922628510769036018307763674292134245474385706367159577256299584023323617560987821743902114026615474337236,107418744342939419664186891182601219235169471688568646072584639228170891215934353093988407976177541435975896961090956942904409039753236787574811008284159]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 577872329958532730990045876546618840104534438575162327819209019944146330834940265112625993847228833996499681791668405279388259226824385744741353140494115362725172079090942112348103640618502306570925368786844675741155459119366220831205936846862818259778564323775880187806009868048587547558780675563859745293992150918896631885289470571756421902386267079985614088341662094172725464864724269559705112392509275809286935799619740336491210300383531049516844927413927081829082560498264299604490782554662899269933657866687434964663497104837301548196040344215034990378074799818324023691247989906306268454332870994568655919288412698747199909793631319905412409599827848381731190676925351809289251792800810453458715690664079617083455304744592054846714481311609769838282699714590082797351055680580206515727007264872819195188274393206537252314843642682527755562908273675656321398694908607232968773596082289459675991633481372063526355102982472382509204473138635157046011827149433552380464162744064497045132350883559391651482773824082407404570126510809197191501960531297202239792873864597669557796308054833580320937319126088990794292293163753687359506199165332756530040208236876892133821190735017819878527250666031673193933460988350856507114658388644328020634960837264038748593454056801282571231170230467658125040034322881802315296776073480680286587479606741103970480253238467261998825675479387674626040169375399927236610122085518624311180067720636603500730403400278282731480565288332592307188579422084341101973068934568514414163521993237618075652137826918465663642913569448877032470717009530986074542877780151506560843560603489467373020746007279974296762988813532610938203817203906634623251468969410228637028808012673429063291159237137253771077412320989543822059450083633022262824271723530129510611385809204730114280046842772185869869739971171977187543049935859685829474353048709719935472098827178506567158385391982622209182300759722623310302368730728534709940188674796568539500352956810807751327886591827003021527007602430071599627667565768828273444771119209380935927447905240550584471242830305174806174549691964953115647684406542469578855813342323417927825410536121884278278104142184590653137532124522103467182685976620092776251606928203689100637449529530246235989822339641964996572629543506484915739394146662703744137453408156361282073242998683566987045952216537819444340305832225472292994099005399282694661429956614365419969079288102692440494369716790579079723499507449480146913696439253684634102395841498110715587453916278233997811244741693002894801265065011637867505547180952980614703607552886566463844309256306328058186203788315942145383569763074776320306676070169304405106950055530493034287907338977694916510931921442760918421438468660985847668753407477879506894630928)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [951960969014134770864398944043779166434403580203697567991676877277185193427250908310454195068919993185975,2582562669242502914488349469547023374796722083642123031682300028531862002866842202147036686936444994499433164031765100216,2582562669242502918968932746151240656224682556107526353350953179152648905658939316557746907027039228185875098478512813754,38182514110635902333957751416868973550620168150324397780989498246228472053158675240241582779652439769921173436091,38483182627596004589892503945590878658763731476768375918073630467316487950672844422149738443606000121735888877244,2582562669242502918968932746151240656892519451972387850898560860881476865973882323156031473433940895745882485159584970429,38483182627596004389643719328005558434230446523372865174070081496380290768137693688816639151670948557083193226943,315254232085266469053720222559376534115850562809506429419039539687809492209090345688557390419231766071257222812382912,312791155594315872084196940220355900582305119126438542360412919310386046586722332959573903908962638057182862180988610,94535325958626158780769667540415792081412640028983221205528685172406005431309412625984938658133210308703370370975612585744445087492790662856,195391512919047283465727886714010828470717045284025720881235484472518536775947808980683432304220251558079287817938850103257570968839903098571,41979616403328617031126451036072502553303587531484443274727592851199523369429904330255671154486354383104439906603018458609358,5124464892984303537271003839248226019550455868946539901202645495765159473176741223109575694515674394913419990112757987023,312791155594304672538865157533100805011691621472464183072888564951477892984525917484900478264195333903464922406303440,468094438073623016411401136898524836414954693464652073503379699970788784636215500342831089878275842590359344416712839897501155949334042087739293254442235680401662260950,34401264537855543892709534736856793,5124467356060794505784291662981946362273961184366592507464230923187613007096310202895619499845455914771789997315025123035,30505942510102213371373151262127836,1952185577370334547990406983543675066077279753686177403481429941634928595406516865842477090673984102290732354564617417437267099760402,1952131423417323941584861722902481299603224308069713537977966789974012331304905460090199738431727866749576525848952501933630002673441,568963797081644037153851146086101034821458986660696602788221466203861795985678484307213289865331351861031,8925191253242001990347982154872622,1408686130622419100713277869528767348548958301976073104214669585048360079204713601148006597166536756231414440843195764208136758605657,4660951425692827952360867083145107215939259351953083758072924769348327390245397527468861995553521351205697413,38182514126314935581337944234941267606888373017825703192012685989858703310425080205855134960228331878697297622977,168827534078626006464205322455644616643,783580255473741105421566441184295868477527361956732900909571912740483748328873103214681976339867161808088457294489963292643515744794816330971088,2592649582828908348286544926707821278328041835634224695338203088115207872560209439301538076897825804346647745036730611683,315254232085266466592829350237832125175462561382816200287077055412337511912969504570460210851000094153187215672457211,11630828274861489667201785998228495220551222761295011417563776087561904036531725014810553197456984638610700999613334402450011214936389631]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 187146308521109534551299283821640359515854159289607800305340090272704263927860582642454796304896312898187340451726367535089925379033779007803270143179062515528076396992709306800081228874962908955820788377668005875937167885670851693732429629027599055372593559006359317247120173917850860879670532500938602091420343751247605209990644659264349344973120591634926139364178347011457941836629264552348769864442644048697520178788246327046649090831789432916810921271822815340385976711339552582288308700188706468259420223597869081180181267654520943632590551836627611767954545715811896917863471223624275306454865852760940721247340092624435968785233253783170168465612415805344287829463987995335631472350976181118080240936266433538262303927231378208558652523403763976810002319810372787751837912088838650806656649758484433430988683423398565430867398766758816338835340874642601430829350983360829693170935437142065977154600195386603884996891853717260338416110540148810133242745457215238124755613078656321967048867232788310699632364015894004034789778073806553173933015118797300924010359399281070428719271645926527454165423482322373253396718882003291991837301644283749409598953546931632359561284161681573461494112348139269362603146036541525684288449038890012643447628143029367534483855338559562006988496572084910192186598415824153613706182045461737836841259086567277190155309341985899639426310975427462344148723169809037098765595891770446753794005939047687752255235462645470002131799398732945354000526151528668069736705579196475727431788254443594643653727481785791115867243226483217548788554770132889150928595164317890347179003615098350920801518826857441331152995887391984195285613396995696409583472262150137165548818133954449443019069072149161411317884482765264526042720945576428983950177022514304662851732579292846666303475875914471646965783459955033796758220577350994696976175186939984655922879410037321157458354672853727259195044931084962437925861942994437713209819277209773351899487410797777088737683843009574485700690408332324486261302965504519365161031346454204247323536369079053005767244581684865995652587953815066447623740658879858933585505715050637904756897252708207306479173165548328410999821463713276146243911219670695016345299189116774526741685640497850417250321118944074258637449572737529906811086825312024977516727412688559061256825581715634230862295341695238729139602025695421643956694845987547347188488499643767552849692614563876194970499678746193683551200266965967857043168574676812911420934398328198176959995269800832187552973207006024415907628596395188772741821556992078309272363353558305811872355570747363004060082857050104189305412976423270822551295257286242940899284569883833660517608433519350636326065451592819045541654312212532491466913448332295605872934832493401607771232469747614614222190979120125498551188032121901165643129079861821462923344665493924143444473633712993533195507173685558918258353695055770317108253441261988596984005796448653900864265589293424222674313)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1164653076557119790599962548750538002506890485392034034112070804748506815302289065618673358665992956330453339350374597941141234777134503561377850,233962301555014424234168026778808662078,171958756209760191904382753602607567762319144818158623164818046696599248932227889758864521318697205648563646404543179881726457920,30912610778067572710270035604977730,2475286600805562054364853201272707252113703816464027951172933068191237941594536003,3496051482825508956677266290761,568963797548903444365105579543332722313165856534656280014924739163325855759050443397834546247318506682442,21156353386434583710338735349484698612268929460269187019978014879098700272315200186747558209817458998258928921553329564268621,38182514110632894597070181878893452542223984232828861090557070518126287977663372715058094355768402946687806584910,312791155594304672539232337346383200862770239406931416930662511268973168707753057990354320902742813812990869223094351,3107082175728649323026608371364013827363050152211638801870557328472657353617984522108251100443799507815658693300945270864,34401264526974030852446775298766929,36030112684215628106932716887841366248104068564668153775556905856989952193930999284439910370145857111989415433211875736795219,4398207114772507318418181807386756663439583951434716362491899873581581789552614003743237578873762925053892323775749404756,2562385146327930426850441482453787818654496942624662734799401164308281899994895915829398697716039870653852235980108576854,23851503041875889094937486171143899959804326816897671006010190975649154563151480043087183961387016644513535238569541236689977197207861336,1408686130622419100713277869528767348548958301976073104225526529139369806511196512196036563035346649934360111424666166426580532967514,174182722363463623607728229412103955086076606600384928840940630846870177282476879359126051643877369636295020973625288803664288574285939849311,1400961865891750084465633453931906457913357092866275424,233962301555043439782004355584941144162,68338373098164914649041795998710427280416646508936563471413697761949971497296612278331669052077740582172182608724110444528855855314123669812109478312038,15578148468979770443927650657155175,1257883702847659410451693942890,208422277568218925617632136238621858616754433026220705959694843166178584773360863622081987773479957686576643162035153759162817037154551707758,315254232085284384550766817490784701797275355159412126221935863238057764183595160489881584621198287036494359027628143,2562385144524194665870237440857324824982206868398472708735634112997779064653017500534637860134326623184402807916417103985,102680481453307633875054341325883136489733688473718,164842445774226607826676279834498316407,38182514079275647587061560066446980476864025324322795202728231275996637569609261229947389232201331102463555647608,2562385147680690954523794920260412484508186603683362156112013432034978015352112376423131014597795431071954828757781559420,51971345103184589459814721558194414991423319637332046454164310823874829253220802667062692483959870046027738932512111335651289062503845204300476354508930,171958756179494519130038802432710857977167761471688597784723456466741734669768472497298054483811937782466549690104051814832912515,19473232726402968975065963192694917,312791155337426096830417299105548839075301388078000381467261405949943611445600860997702983267961247916802613132245131,38182514110632894597029436683214697768464012875627759582806946714019633140401226767808472200528036502458842855775,4660951429520617016238944907618981661189454696731904245945120457197971056746925210382005570207461382159448448,38182514110632894597029436683214697768464012875627759582414627855557965592661489928857993049521639287179840698840,9339695328109120098723627791249641355645925801749775392139484351695610250633573190854959827301098853020842457,4660951429520617016238944907618981661189454696731904245945120457197971056746925210372333868376533980453911024,7140241034360322990550284150929598934255320316750588779174063409642784957985115451355792256584239625199784213783865358099868360671239561177501715137973094300159]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2957564748755496341371697579521221114559810375696094244397250993123053117025528450727346686137241262238077895227607520806982945930856982402664734656033435527551918076951076032809791066462478166524443442359921291206345283404965938919944225180863665452084936493543531258037927762355440257252635971350245391688421147850580956142464477557087888030912995097595534034078375061007958494552549801654767843100100376951986649992286813319394077130473302473823632326533130150174293795349082319326628561861277367147001695414498333941701703310594620392598109080832981235533051834219969018251928776367005751468124423778415801801702681688462631347033061912515815578799787689919962783347691445715170524846124194939573439333692795310346244059424890515698568165957440281907698409696530613122772548588193129009929793859761128747021684515591921821107453799169588564779170698756163588508707016425414655129889473751571724157275036536213563304626055614953874210100284257817625127846443525857051437086647005149911027754736480417855429406024852350680525378677735000389370870131676152629829027680423506196933208087567713180302697079775291444293644189257813298261576931362979429532511241811716957910002330756829162250298228507368276382642405777142976773313152295104425229269961364695832715917310186714680156338987215730398182104535270195460792866987840504237003529418150951024946587375099195660274275878984483842060142637723031765539855332599768643805065041161886478043835663407739195760083955592524512749044408895727287799517191729688207005617148773240440300162193572337369376837518947827036501712754779210738020120686007597700895571876028130357464156785362952114280602259400333911894466491377454652716027841932831039712173725244292717507960247325046273929363806270212773559915605432072812555795872568201031567776977888986798278295933819553453492277412827913681197203652740803237176852640425942113318763775297377105494606225525500034580482437981567816431475275102375877762233056178404963397716074876495516188013595031451927290234464597091027968136553504998756984252904032675460996010858836715212388885513274530607014127248489622049033466636222704324346685024183446116391575180882402853252396651212720220286802969684870145181907296445615387900867446882421185140167010207767967803532556401946494498400615624200033889262161686109901682517257375265881458123887700342432800277455434985867665531821504577540028819675198444211058862499727469493930468212302036878686153227770211532380869759748550786432428565060259338105311084009735451214294650257576457730161635010992735536193956087091722102417005744556786595140889174901094763637065262182781851585591596771564570504218645554223012621782915686685385615720658002095697659924401436417743950924532778330147897838961964522596418913192707372848184718220076696439213218877486530140190625533917622576773814611203955091179034782478256252665620362020168338966333408119783124563685637506415221458463089241823038639515423082918674539759838715385369765799052538514190789529262152433)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4660951425692828074587501815279324426648444087783409874809414783399827358346362928464633896835871640341559825,31414765572441983592694906166812543801733388732032547461864264293365889412653796247577806954821098301781992254723538817730077034769953053103745017825009609536782701548626098790,568963797081644037153426157610486720695710369910495051514938237230408512141043474352603285756506286439297,75909557226681997960015265130364865093886179570332514209578544029731986251220865016320717349657924667099668659079,568963797081644037153426157610486720695710369910495012603187091254277548236885483466609147537833569926121,538121829633602581934603078718994663300724004194776284623931651058293454461718389158426155633671938298967506985008108,3722383904491545510405557627927971196175472376833248419772434218296300415497015888773426031033851129741223304412400827375,4660951431434461400424080341444921109917373391415927497931784008771714999709228232528207555994447196224338931,11539956796952779282284046832720387162942293753432627744130049483324190338638153808124221329447093193505940404964497306182974951884176383]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2531605664905837164846351719089164825291569598293986642733508180670445963063668141419173442845268398156760433654478615264836137737267756118055096862581242752612760500309609928593859048438083910272849734012412827335246833150931077311603698587963849945610233325332401029355712105473324073849648975904049833944418524413148568119619324562102766290761109694011296128043239990395147971420994033363854187765801167701726260929426459510566245494653902749769101359120278137942750732081683752211521997353427124434039573686747014898965886214834893721975328548355389419798557178166218120160020629568364369753286598415427905211012348464645049126023534592345697293596729957102365827806524406008683549324113220886218298008232348989111413347863689404379038886327346469265650915856552291477860302815062319222872345352973365308345945122620160175865506821844362539538069789102690101868911742313311053087317553689151384149780248229638528952494393677072053072629625133852308601460459543294072660772667112929322311809705999431347364145904993872192976242487353529834669522794276419772707200393433183470029142915549691523449499871103471866645613030259783276004023997951365353188847959192602100822346506667437030501100239753995419827103111994182358512082840299241437820620575649442803855512709257102429691388290289720980040004292253102798912435298813310945369286904533073268440989456114047981788376202077884393695706939919581141968480398584448723843747980926752573750850220124750556028616794398621269875212453332126593898392922973130854577516951648882903886865158522882780899846508509802125531951293180694513929179811095766508477854090807090022239795907366235648126101453487616366432620770150181370195926323598263400135156411920015997336945204910883277717752089502655475534117939872656160123671150416851163091471422567272806690718683881673183118620307772028164906077097923382673643610686504815076555718977676232480923902497412973331305511610084012080307984086720838036581175305517802063895347335412793049226923684751498062891571105833911037281824411602961162856457773347428873981298938608992498384786553170452612235652989072650819016902187392469576394532524778585432634949238999367750651274341407572735866329854965867691087389424082716867111893524450595935236937695659421196919931679579291450626123279984501630055193076489680872994352797871353290367388923000811935090793296458639824305662720320766076758077174316472598658193303604641269855736770846489297219919431879238045974860301380528661166049851744475440577944438462338138605305097064968045990065038710130599819288011374911018945165968736008990632316032320277709000398664914136069712929065704509862648545016027623531026279326924893594591353873033295975327575836226002850034683677470574744096644474934835219596012495127101431446793716538057536969889437506336166280765787826312850891679518081111228174589180806901907020698400660)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [8478221253777206497690471375144820223684763460017666408467100430343611563609981706401566502796690]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 403 s22 15360 (Replay.Compact.unpack 403 15360 1114982184166611553402966555134421852828413019970008047820910741984370178348053946311844732282711290890242346018536268872212359324660915915007552696361440641968833236002217807577725542264512052675612460233811043176797024377077658131723658999427895420967806972283173423948629554426256585097712269556590696372323995355350800795240184730788180061517739647805471145580119473738864853515998284360146481696316366922548185759094745450695531400841560274485922523591094017318504251585069410895536708893477223670861802470097792162076073263687837148588404268292100732617004737324212807080279283877364345296239915375971758123205508722013503538759786738129505917820015312647895347236616615805278689618868206066521574241266699911409668735013344325092190487705715553401892819251915735337364390394822339787998741883367880515253474607034403152151456895327906860356830893988015557266335956482558787955870773424721537830394577126456871134755746894063371056446174673027655781040269794316368177762136137776468810314781253087527782832512600642853189912917514589070660126397597998486832225860732916119644042290392942325628067442289983649959061548879184936957341106712961808866991610505008092209732078413658815742799091148778930300956587064415841085803623448898114138373228128828916017871676364945135184030723171305049285724113486017524953208844129168000842006201009821312984903960371555138156175872068268445396869268422508755774744960465644944897479085073794531476318693980076178457332382671527621308091077853742583823088717984977377498322834120026217504974046381410181204694351860340391047554810708924039095645390004857016212927398740727741701522684073374554415162599017907968565766496670710483012729608892659664030999962911423609387045347566545751116486962947482256994921230376739770340942764149506523081022695804093526842590359183563421659093170663759598576535280510417856053433049102350332389383553127785480667063045767951809373299246586306149291465680200576388176964963671590385465716362874152027946517614946925432092537710015633543926104471819978122921525415229380184050888044758627352797515805278791207664631072762863207374165917816555441665474824701963618354609764824797782947262768951584225376637087465351604731434410104108376)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967241240388821750271852138243478013510033403800442080919560 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15762
  rw [show get s23 15762 = 32566525340634699967241240388821750271852138243478013510033403800442080919560 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967241240388821750271852138243478013510033403800442080919560)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b39 : f 39 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967241240388821750271852138243478013510033403800442080919560 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967241240388821750271852138243478013510033403800442080919560 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=79 ∨ z.val=97 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=145 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b12,b13,b20,b22,b36,b39,b48,b49,b61,b63,b65,b72,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b12 : total t p u 12 = true := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b72 : total t p u 72 = true := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b8 b9 b12 b13 b20 b22 b36 b39 b48 b49 b61 b63 b65 b72 b76 b77 b84 b86 b91 b112 b113 b125 b127
