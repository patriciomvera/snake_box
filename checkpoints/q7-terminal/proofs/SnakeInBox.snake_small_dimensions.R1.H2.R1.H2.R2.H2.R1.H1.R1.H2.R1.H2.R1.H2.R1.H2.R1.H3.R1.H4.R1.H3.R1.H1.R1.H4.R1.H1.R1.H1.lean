import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72022507954179) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37933755179011)))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4276485)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4342023))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 40134925950981) (leaf 40134926016521)) (.fork (leaf 653673446876986924340606976004) (.fork (leaf 57729259741193) (leaf 4227337)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342031) (leaf 18143082831885)) (.fork (leaf 18143082831881) (.fork (leaf 44532435656719) (leaf 79716807745551)))) (.fork (.fork (leaf 18143082815497) (leaf 79716807745549)) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))))) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4374801)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 64327134912533) (leaf 4243733)) (.fork (leaf 4325653) (.fork (leaf 47832446984199) (leaf 688339998553290462583100424198))))) (.fork (.fork (.fork (leaf 4325655) (leaf 85218258296859)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 18143888236565) (leaf 18143888236557)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732817) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4342049))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 30239724216359)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 57727112241161))))) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4358441) (leaf 32438747504683)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4309291)))) (.fork (.fork (leaf 4358443) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 25841409253391)) (.fork (leaf 96210421899303) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 63225878454323)))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4325683)) (.fork (leaf 4358451) (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 57] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4358453) (leaf 34638307680295)) (.fork (leaf 65424633258023) (.fork (leaf 100609005346855) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 4358455) (.fork (leaf 32439015923739) (leaf 67623924949019)))) (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 33538661785629)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823216672815)) (.fork (leaf 70927023349823) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 44535388905541) (leaf 48933972287557))))) (.fork (.fork (.fork (leaf 51132995575877) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 47834057990151) (leaf 807196751205662003570263212038)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 807196751205625974773244248070) (leaf 44535523123271)) (.fork (leaf 48934106505287) (leaf 4391239))) (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 48933166964745) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4243787)))) (.fork (.fork (leaf 4292939) (leaf 4342091)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))))) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 4391245) (.fork (leaf 43435743043599) (leaf 827006209981051255051862458382)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 69826438225999)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943))))) (.fork (.fork (.fork (leaf 4391247) (leaf 44535523156041)) (.fork (leaf 44535523155985) (.fork (leaf 44535523123217) (leaf 44535388905489)))) (.fork (.fork (leaf 50033618231379) (leaf 63227757764691)) (.fork (leaf 48934106603603) (.fork (leaf 841863304062557166928214507588) (leaf 4227413)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 48934106603593)))) (.fork (.fork (leaf 851768033450251791294591041560) (leaf 4342105)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 51133398294605)) (.fork (leaf 69825364451407) (.fork (leaf 69825364418639) (leaf 69825364353055)))) (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 124801751228515) (.fork (leaf 124801348558915) (leaf 124802288115811)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (leaf 4227429) (leaf 4358501)) (.fork (leaf 61029942616163) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 57731273269289) (leaf 57731139051561)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 891386950410734484999266664520) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4358505)))) (.fork (.fork (leaf 4391273) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 58830516477995) (leaf 59930564993069))))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 69826438324303)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291535) (leaf 69826438291503)))) (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 64329148555315)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64329148440629) (leaf 64328208916533)) (.fork (leaf 921101138278652443468940214356) (leaf 4243829))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 4301323) (.fork (leaf 69827243696219) (leaf 69827243696187))))) (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (leaf 137997233119291) (leaf 4268551)) (.fork (leaf 4235779) (.fork (leaf 74225961426947) (leaf 80823031193603)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4538757) (leaf 83022322917507)))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 84122371432583)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 970605443289473469417939566600) (.fork (leaf 88520954880137) (leaf 101716168220809))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 980510172086854270676569718796) (leaf 4424077)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423)) (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 79724190736521) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (.fork (leaf 4473237) (leaf 4522389)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)) (.fork (leaf 101717107744919) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4522391) (leaf 4538775)) (.fork (leaf 101715094462613) (.fork (leaf 101715094462601) (leaf 88520954912905)))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 136903761797273) (leaf 4424089))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545))))) (.fork (.fork (.fork (leaf 87421711769627) (leaf 120407060602907)) (.fork (leaf 87421577486363) (.fork (leaf 87421577420827) (leaf 102814740275227)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 121506840682651) (.fork (leaf 121506572230805) (leaf 87421577519247)))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (leaf 4407711) (leaf 123705863954585)) (.fork (leaf 123705863954577) (.fork (leaf 123705863938201) (leaf 123705863938193)))) (.fork (.fork (leaf 123705863905425) (leaf 124805644050563)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413499013)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 105015642808487)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4555181) (.fork (leaf 131403384741935) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 132503030833321)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099)))) (.fork (.fork (leaf 133602945179827) (leaf 102816619585587)) (.fork (leaf 133602945163315) (.fork (leaf 101717107974323) (leaf 99516876496949)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4571573) (leaf 135802505322675)))) (.fork (.fork (leaf 135801968418967) (leaf 135801968418871)) (.fork (leaf 135802505322647) (.fork (leaf 135801968189495) (leaf 1084509830141125496230477217846)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 123, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 136905775063223)) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 136901614297241)))) (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 139100906021037)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 139100905906333)))) (.fork (.fork (leaf 105015911309487) (leaf 1104319288916514748262704726078)) (.fork (leaf 1104319288916514748262704857150) (.fork (leaf 4407743) (leaf 4555199)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 87, 127, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 1119166711812874212685653246020) (leaf 1119161876109595754168954421316))))) (.fork (.fork (.fork (leaf 1119166712108040133912984830020) (leaf 119311307448517)) (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4538821)))) (.fork (.fork (leaf 4587973) (leaf 113812943986823)) (.fork (leaf 127007083520135) (.fork (leaf 118211393151111) (leaf 1124119076801887445271303995462)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231)) (.fork (leaf 4456903) (.fork (leaf 4587975) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 136904835801289)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (.fork (leaf 131406606491847) (leaf 122609439662223)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 123709085573321) (leaf 132505178595529))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 132505178595473)) (.fork (leaf 132506252353741) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134705007206549) (leaf 134704470204565)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 135804653068499) (.fork (leaf 122609976533143) (leaf 135804653068439))))) (.fork (.fork (.fork (leaf 135804653068375) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163730740281207899548793618518) (leaf 123710025179351)))) (.fork (.fork (leaf 4407767) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 122610379350171) (leaf 121510733439131)))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245066907) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 139103322218709) (.fork (leaf 139103322218653) (leaf 1178595087880760525202285363292)))) (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (leaf 4538847)) (.fork (leaf 4587999) (.fork (leaf 123710025212113) (leaf 123709890896033)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 129207986053219) (leaf 133606166782051)))) (.fork (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 134705544192197)))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4473317)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588009) (leaf 138004750229731)) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423)))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 132507192107241) (leaf 132507192074449)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899)))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716307)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344083) (leaf 135805995344051)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 139104933028083) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440055) (leaf 136905775308983)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 1242968575345848894931856703606)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4522487)))) (.fork (.fork (leaf 4555255) (leaf 4588023)) (.fork (leaf 136905775554745) (.fork (leaf 136905641238713) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163835)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1138699) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875)))) (.fork (.fork (leaf 1531963) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1597507) (leaf 1613893)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 4 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1679437))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841)))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 56 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 100615045177361) (.fork (leaf 137998441078801) (leaf 118209244749871)))) (.fork (.fork (leaf 138000722780211) (leaf 138000856997941)) (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1335307)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 548875) (leaf 1597451)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 26 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 42 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 16 1 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),⟨(jointC h 4 0 32 0 (by decide)),(jointC h 4 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14228217940) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 1 35 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩,⟨(jointC h 4 1 59 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422977096)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 16644202616)))) (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 16 1 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 548899) (leaf 1597475))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362632278) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 0 32 0 (by decide)),(jointC h 16 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 16 1 42 0 (by decide)),⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 136351522422836)))) (.fork (.fork (leaf 138550545711156) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603)))) (.fork (.fork (leaf 16913031292) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 136352864600136)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩,⟨(jointC h 32 0 59 0 (by decide)),⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138551887888456) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (leaf 117661971955796) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 136353804124246) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2433163)))) (.fork (.fork (leaf 2465803) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (leaf 2744331))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3580043) (leaf 3743883))))) (.fork (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4169739)))) (.fork (.fork (leaf 4169867) (leaf 17516593168)) (.fork (leaf 19932512272) (.fork (leaf 20200947728) (leaf 20335165456)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 7 0 1 0 (by decide))⟩,⟨(endpointC h 7 0 19 0 (by decide)),⟨(endpointC h 7 0 21 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20737818640) (leaf 20872036368)) (.fork (leaf 21543125008) (.fork (leaf 22079995920) (leaf 22348431376)))) (.fork (.fork (leaf 22482649104) (leaf 23959044112)) (.fork (leaf 27448705040) (.fork (leaf 28925100048) (leaf 29327753232))))) (.fork (.fork (.fork (leaf 30669930512) (leaf 31475236880)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984)))) (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2433171) (.fork (leaf 2629779) (leaf 2728083)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 26 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 35 0 (by decide)),(endpointC h 7 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 38 0 (by decide)),(endpointC h 7 0 49 0 (by decide))⟩,⟨(endpointC h 7 0 11 1 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 41 1 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3350675) (leaf 3530899)) (.fork (leaf 3580051) (leaf 3842195))) (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 4169875) (.fork (leaf 2236451) (leaf 2236579))))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (.fork (leaf 2531363) (leaf 2629667)))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 2727971) (leaf 2744355)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 8 1 61 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3580067) (leaf 3743907)))) (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4136995) (leaf 4137123))))) (.fork (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 20738064430) (.fork (leaf 21543370798) (leaf 22080241710)))) (.fork (.fork (leaf 22348677166) (leaf 22482894894)) (.fork (leaf 26912079918) (.fork (leaf 27448950830) (leaf 30670176302)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 11 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 0 59 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 25 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 38 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 33891401774) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22348726324))))) (.fork (.fork (.fork (leaf 22482944052) (leaf 26912129076)) (.fork (leaf 27448999988) (.fork (leaf 28925394996) (leaf 30670225460)))) (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 33891450932) (.fork (leaf 34159886388) (leaf 18322210870)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 11 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 59 1 (by decide)),⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932823606) (leaf 20335476790)) (.fork (leaf 21543436342) (.fork (leaf 22080307254) (leaf 22348742710)))) (.fork (.fork (leaf 22482960438) (leaf 22885613622)) (.fork (leaf 26912145462) (.fork (leaf 28925411382) (leaf 29328064566))))) (.fork (.fork (.fork (leaf 30670241846) (leaf 32280854582)) (.fork (leaf 33354596406) (.fork (leaf 33891467318) (leaf 34159902774)))) (.fork (.fork (leaf 2138307) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2433091) (leaf 2433219)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 38 0 (by decide)),(endpointC h 26 0 41 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 1 0 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2465859) (leaf 2482243)) (.fork (leaf 2482371) (leaf 2531395))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2728003))))) (.fork (.fork (.fork (leaf 2728131) (leaf 2744387)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3350723)))) (.fork (.fork (leaf 3579971) (leaf 3580099)) (.fork (leaf 3743939) (.fork (leaf 3940419) (leaf 3940547)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 21 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 1 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 25 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137027) (.fork (leaf 4137155) (leaf 4169795)))) (.fork (.fork (leaf 4169923) (leaf 17517051976)) (.fork (leaf 18322358344) (.fork (leaf 19932971080) (leaf 20335624264))))) (.fork (.fork (.fork (leaf 20738277448) (leaf 20872495176)) (.fork (leaf 21543583816) (.fork (leaf 22080454728) (leaf 22348890184)))) (.fork (.fork (leaf 22483107912) (leaf 23019978824)) (.fork (leaf 26912292936) (.fork (leaf 27449163848) (leaf 28925558856)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 0 59 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 35 0 1 0 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 38 0 (by decide)),(endpointC h 35 0 42 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328212040) (leaf 32281002056)) (.fork (leaf 33354743880) (leaf 33891614792))) (.fork (.fork (leaf 34160050248) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20201455694) (leaf 20335673422))))) (.fork (.fork (.fork (leaf 20738326606) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 22348939342) (leaf 26912342094)))) (.fork (.fork (leaf 27449213006) (leaf 29328261198)) (.fork (leaf 32281051214) (.fork (leaf 33354793038) (leaf 33891663950)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 21 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 47 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34160099406) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (leaf 22348988500) (leaf 26912391252)) (.fork (leaf 27449262164) (.fork (leaf 28925657172) (leaf 29328310356))))) (.fork (.fork (.fork (leaf 30670487636) (leaf 32281100372)) (.fork (leaf 33354842196) (.fork (leaf 33891713108) (leaf 34160148564)))) (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 22349004886)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 37 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 11 1 (by decide)),⟨(endpointC h 41 0 22 1 (by decide)),(endpointC h 41 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 35 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 41 0 59 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 28925673558)) (.fork (leaf 33354858582) (.fork (leaf 33891729494) (leaf 34160164950)))) (.fork (.fork (leaf 18322751608) (leaf 19933364344)) (.fork (leaf 20201799800) (.fork (leaf 20336017528) (leaf 21543977080))))) (.fork (.fork (.fork (leaf 22080847992) (leaf 22349283448)) (.fork (leaf 22483501176) (.fork (leaf 26912686200) (leaf 27449557112)))) (.fork (.fork (leaf 29328605304) (leaf 29462823032)) (.fork (leaf 30670782584) (.fork (leaf 32281395320) (leaf 33355137144)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 22 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 42 0 59 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩,⟨(endpointC h 59 0 21 0 (by decide)),⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩,⟨(endpointC h 59 0 38 0 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 26 1 (by decide))⟩,⟨(endpointC h 59 0 35 1 (by decide)),⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34160443512) (leaf 18322784380)) (.fork (leaf 19933397116) (.fork (leaf 20201832572) (leaf 20336050300)))) (.fork (.fork (leaf 20738703484) (leaf 21544009852)) (.fork (leaf 22080880764) (.fork (leaf 22349316220) (leaf 22483533948))))) (.fork (.fork (.fork (leaf 22886187132) (leaf 24094146684)) (.fork (leaf 26912718972) (.fork (leaf 27449589884) (leaf 29328638076)))) (.fork (.fork (leaf 30670815356) (leaf 31610339452)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩,⟨(endpointC h 61 0 19 0 (by decide)),⟨(endpointC h 61 0 21 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 35 0 (by decide)),⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 50 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 42 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022507954179) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37933755179011)))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4276485)))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4342023))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 40134925950981) (leaf 40134926016521)) (.fork (leaf 653673446876986924340606976004) (.fork (leaf 57729259741193) (leaf 4227337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4342031) (leaf 18143082831885)) (.fork (leaf 18143082831881) (.fork (leaf 44532435656719) (leaf 79716807745551)))) (.fork (.fork (leaf 18143082815497) (leaf 79716807745549)) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))))) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4374801)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 64327134912533) (leaf 4243733)) (.fork (leaf 4325653) (.fork (leaf 47832446984199) (leaf 688339998553290462583100424198))))) (.fork (.fork (.fork (leaf 4325655) (leaf 85218258296859)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 18143888236565) (leaf 18143888236557)))))) (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732817) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4342049))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 30239724216359))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 57727112241161))))) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4358441) (leaf 32438747504683)))))) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4309291)))) (.fork (.fork (leaf 4358443) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 25841409253391)) (.fork (leaf 96210421899303) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 63225878454323)))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4325683)) (.fork (leaf 4358451) (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028)))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4358453) (leaf 34638307680295)) (.fork (leaf 65424633258023) (.fork (leaf 100609005346855) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 4358455) (.fork (leaf 32439015923739) (leaf 67623924949019)))) (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 33538661785629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (leaf 69823350956087))) (.fork (.fork (leaf 69823350956079) (leaf 69823216672815)) (.fork (leaf 70927023349823) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 44535388905541) (leaf 48933972287557))))) (.fork (.fork (.fork (leaf 51132995575877) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 47834057990151) (leaf 807196751205662003570263212038)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 807196751205625974773244248070) (leaf 44535523123271)) (.fork (leaf 48934106505287) (leaf 4391239))) (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 48933166964745) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923)))))) (.fork (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4243787)))) (.fork (.fork (leaf 4292939) (leaf 4342091)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))))) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 4391245) (.fork (leaf 43435743043599) (leaf 827006209981051255051862458382))))))) (.fork (.fork (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 69826438225999)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943))))) (.fork (.fork (.fork (leaf 4391247) (leaf 44535523156041)) (.fork (leaf 44535523155985) (.fork (leaf 44535523123217) (leaf 44535388905489)))) (.fork (.fork (leaf 50033618231379) (leaf 63227757764691)) (.fork (leaf 48934106603603) (.fork (leaf 841863304062557166928214507588) (leaf 4227413)))))) (.fork (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 48934106603593)))) (.fork (.fork (leaf 851768033450251791294591041560) (leaf 4342105)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 51133398294605)) (.fork (leaf 69825364451407) (.fork (leaf 69825364418639) (leaf 69825364353055)))) (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 124801751228515) (.fork (leaf 124801348558915) (leaf 124802288115811)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (leaf 4227429) (leaf 4358501)) (.fork (leaf 61029942616163) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 57731273269289) (leaf 57731139051561)))))) (.fork (.fork (.fork (.fork (leaf 891386950410734484999266664520) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4358505)))) (.fork (.fork (leaf 4391273) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 58830516477995) (leaf 59930564993069))))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 69826438324303)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291535) (leaf 69826438291503)))) (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 64329148555315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64329148440629) (leaf 64328208916533)) (.fork (leaf 921101138278652443468940214356) (leaf 4243829))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 4301323) (.fork (leaf 69827243696219) (leaf 69827243696187))))) (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323)))) (.fork (.fork (leaf 137997233119291) (leaf 4268551)) (.fork (leaf 4235779) (.fork (leaf 74225961426947) (leaf 80823031193603)))))) (.fork (.fork (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4538757) (leaf 83022322917507)))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 84122371432583)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 970605443289473469417939566600) (.fork (leaf 88520954880137) (leaf 101716168220809))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 980510172086854270676569718796) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423)) (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 79724190736521) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (.fork (leaf 4473237) (leaf 4522389)))))) (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)) (.fork (leaf 101717107744919) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4522391) (leaf 4538775)) (.fork (leaf 101715094462613) (.fork (leaf 101715094462601) (leaf 88520954912905)))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 136903761797273) (leaf 4424089))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545))))) (.fork (.fork (.fork (leaf 87421711769627) (leaf 120407060602907)) (.fork (leaf 87421577486363) (.fork (leaf 87421577420827) (leaf 102814740275227)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 121506840682651) (.fork (leaf 121506572230805) (leaf 87421577519247)))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (leaf 4407711) (leaf 123705863954585)) (.fork (leaf 123705863954577) (.fork (leaf 123705863938201) (leaf 123705863938193)))) (.fork (.fork (leaf 123705863905425) (leaf 124805644050563)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413499013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 105015642808487)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4555181) (.fork (leaf 131403384741935) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 132503030833321)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099)))) (.fork (.fork (leaf 133602945179827) (leaf 102816619585587)) (.fork (leaf 133602945163315) (.fork (leaf 101717107974323) (leaf 99516876496949)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4571573) (leaf 135802505322675)))) (.fork (.fork (leaf 135801968418967) (leaf 135801968418871)) (.fork (leaf 135802505322647) (.fork (leaf 135801968189495) (leaf 1084509830141125496230477217846)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 136905775063223)) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 136901614297241)))) (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 139100906021037)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 139100905906333)))) (.fork (.fork (leaf 105015911309487) (leaf 1104319288916514748262704726078)) (.fork (leaf 1104319288916514748262704857150) (.fork (leaf 4407743) (leaf 4555199))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 1119166711812874212685653246020) (leaf 1119161876109595754168954421316))))) (.fork (.fork (.fork (leaf 1119166712108040133912984830020) (leaf 119311307448517)) (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4538821)))) (.fork (.fork (leaf 4587973) (leaf 113812943986823)) (.fork (leaf 127007083520135) (.fork (leaf 118211393151111) (leaf 1124119076801887445271303995462)))))) (.fork (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 114912858284231)) (.fork (leaf 4456903) (.fork (leaf 4587975) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 136904835801289)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (.fork (leaf 131406606491847) (leaf 122609439662223))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 123709085573321) (leaf 132505178595529))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 132505178595473)) (.fork (leaf 132506252353741) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 134705007206549) (leaf 134704470204565)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 135804653068499) (.fork (leaf 122609976533143) (leaf 135804653068439))))) (.fork (.fork (.fork (leaf 135804653068375) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163730740281207899548793618518) (leaf 123710025179351)))) (.fork (.fork (leaf 4407767) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 122610379350171) (leaf 121510733439131)))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245066907) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 139103322218709) (.fork (leaf 139103322218653) (leaf 1178595087880760525202285363292)))) (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (leaf 4538847)) (.fork (leaf 4587999) (.fork (leaf 123710025212113) (leaf 123709890896033)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 129207986053219) (leaf 133606166782051)))) (.fork (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 134705544192197)))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4473317)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 1208304440340565946931072008296) (leaf 4424169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588009) (leaf 138004750229731)) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423)))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 132507192107241) (leaf 132507192074449)))))) (.fork (.fork (.fork (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899)))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716307)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344083) (leaf 135805995344051))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 139104933028083) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440055) (leaf 136905775308983)))))) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 1242968575345848894931856703606)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4522487)))) (.fork (.fork (leaf 4555255) (leaf 4588023)) (.fork (leaf 136905775554745) (.fork (leaf 136905641238713) (leaf 1247920940039696207939779362936))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163835)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1138699) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875)))) (.fork (.fork (leaf 1531963) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1597507) (leaf 1613893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1679437))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841)))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1990771) (.fork (leaf 2007157) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 100615045177361) (.fork (leaf 137998441078801) (leaf 118209244749871)))) (.fork (.fork (leaf 138000722780211) (leaf 138000856997941)) (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1335307)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 548875) (leaf 1597451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14228217940) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))))) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422977096)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 16644202616)))) (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 548899) (leaf 1597475))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 14362632278) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 100067638165556) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 136351522422836)))) (.fork (.fork (leaf 138550545711156) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603)))) (.fork (.fork (leaf 16913031292) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 136352864600136)))))) (.fork (.fork (.fork (.fork (leaf 138551887888456) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (leaf 117661971955796) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 136353804124246) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2433163)))) (.fork (.fork (leaf 2465803) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (leaf 2744331))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3580043) (leaf 3743883))))) (.fork (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4169739)))) (.fork (.fork (leaf 4169867) (leaf 17516593168)) (.fork (leaf 19932512272) (.fork (leaf 20200947728) (leaf 20335165456)))))) (.fork (.fork (.fork (.fork (leaf 20737818640) (leaf 20872036368)) (.fork (leaf 21543125008) (.fork (leaf 22079995920) (leaf 22348431376)))) (.fork (.fork (leaf 22482649104) (leaf 23959044112)) (.fork (leaf 27448705040) (.fork (leaf 28925100048) (leaf 29327753232))))) (.fork (.fork (.fork (leaf 30669930512) (leaf 31475236880)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984)))) (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2433171) (.fork (leaf 2629779) (leaf 2728083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3350675) (leaf 3530899)) (.fork (leaf 3580051) (leaf 3842195))) (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 4169875) (.fork (leaf 2236451) (leaf 2236579))))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2482211) (.fork (leaf 2531363) (leaf 2629667)))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 2727971) (leaf 2744355)))))) (.fork (.fork (.fork (.fork (leaf 3285027) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3580067) (leaf 3743907)))) (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4136995) (leaf 4137123))))) (.fork (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 20738064430) (.fork (leaf 21543370798) (leaf 22080241710)))) (.fork (.fork (leaf 22348677166) (leaf 22482894894)) (.fork (leaf 26912079918) (.fork (leaf 27448950830) (leaf 30670176302))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 33891401774) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22348726324))))) (.fork (.fork (.fork (leaf 22482944052) (leaf 26912129076)) (.fork (leaf 27448999988) (.fork (leaf 28925394996) (leaf 30670225460)))) (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 33891450932) (.fork (leaf 34159886388) (leaf 18322210870)))))) (.fork (.fork (.fork (.fork (leaf 19932823606) (leaf 20335476790)) (.fork (leaf 21543436342) (.fork (leaf 22080307254) (leaf 22348742710)))) (.fork (.fork (leaf 22482960438) (leaf 22885613622)) (.fork (leaf 26912145462) (.fork (leaf 28925411382) (leaf 29328064566))))) (.fork (.fork (.fork (leaf 30670241846) (leaf 32280854582)) (.fork (leaf 33354596406) (.fork (leaf 33891467318) (leaf 34159902774)))) (.fork (.fork (leaf 2138307) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2433091) (leaf 2433219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2465859) (leaf 2482243)) (.fork (leaf 2482371) (leaf 2531395))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2728003))))) (.fork (.fork (.fork (leaf 2728131) (leaf 2744387)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3350723)))) (.fork (.fork (leaf 3579971) (leaf 3580099)) (.fork (leaf 3743939) (.fork (leaf 3940419) (leaf 3940547)))))) (.fork (.fork (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137027) (.fork (leaf 4137155) (leaf 4169795)))) (.fork (.fork (leaf 4169923) (leaf 17517051976)) (.fork (leaf 18322358344) (.fork (leaf 19932971080) (leaf 20335624264))))) (.fork (.fork (.fork (leaf 20738277448) (leaf 20872495176)) (.fork (leaf 21543583816) (.fork (leaf 22080454728) (leaf 22348890184)))) (.fork (.fork (leaf 22483107912) (leaf 23019978824)) (.fork (leaf 26912292936) (.fork (leaf 27449163848) (leaf 28925558856)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29328212040) (leaf 32281002056)) (.fork (leaf 33354743880) (leaf 33891614792))) (.fork (.fork (leaf 34160050248) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20201455694) (leaf 20335673422))))) (.fork (.fork (.fork (leaf 20738326606) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 22348939342) (leaf 26912342094)))) (.fork (.fork (leaf 27449213006) (leaf 29328261198)) (.fork (leaf 32281051214) (.fork (leaf 33354793038) (leaf 33891663950)))))) (.fork (.fork (.fork (.fork (leaf 34160099406) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (leaf 22348988500) (leaf 26912391252)) (.fork (leaf 27449262164) (.fork (leaf 28925657172) (leaf 29328310356))))) (.fork (.fork (.fork (leaf 30670487636) (leaf 32281100372)) (.fork (leaf 33354842196) (.fork (leaf 33891713108) (leaf 34160148564)))) (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 22349004886))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 28925673558)) (.fork (leaf 33354858582) (.fork (leaf 33891729494) (leaf 34160164950)))) (.fork (.fork (leaf 18322751608) (leaf 19933364344)) (.fork (leaf 20201799800) (.fork (leaf 20336017528) (leaf 21543977080))))) (.fork (.fork (.fork (leaf 22080847992) (leaf 22349283448)) (.fork (leaf 22483501176) (.fork (leaf 26912686200) (leaf 27449557112)))) (.fork (.fork (leaf 29328605304) (leaf 29462823032)) (.fork (leaf 30670782584) (.fork (leaf 32281395320) (leaf 33355137144)))))) (.fork (.fork (.fork (.fork (leaf 34160443512) (leaf 18322784380)) (.fork (leaf 19933397116) (.fork (leaf 20201832572) (leaf 20336050300)))) (.fork (.fork (leaf 20738703484) (leaf 21544009852)) (.fork (leaf 22080880764) (.fork (leaf 22349316220) (leaf 22483533948))))) (.fork (.fork (.fork (leaf 22886187132) (leaf 24094146684)) (.fork (leaf 26912718972) (.fork (leaf 27449589884) (leaf 29328638076)))) (.fork (.fork (leaf 30670815356) (leaf 31610339452)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,2765985240045063563453917433716852173705223,200727545178449032575235703444225953805,180786690887054981592196098807461842960,42512821916204311943080085215842325,180786690887057399443871323876139208726,32886730854116157514563312765433374896712696565786,4496476306026850073976747790363,40161567950068951842328705229721631,334986226631124635566015799560618381344,1644360053834124851059899494347431228936227,180786690877151461277949113996616962087,43567269502090665129625028923592745,196739373710084838716613996437802586154,4753999269073820604872522731563,3169205089899514502266808700977,334986226631124635566015735788138663987,145237708852,337644682622678749505226878858565652536,147387617337,146314006589,139865002046,136650199104,133428187202,146311647301,146312695878,42918648374063510722972253082226760,3288099320137791868688260272201,3288099321908733349556975439946,3268289863133344097525284802635,304675872088281061843701836,39674790119581311752153971198857297,206045106109543777467506054760994902099,1644360053834124851057981014944967000494165,196739374185455023761055332349967994966,212681753306747125441132805437084668029,26936109646286007343011323707789452,220668399459944399538034935507264639119,43162096766047774152942870219264145,271180036964453118732863071963556090002,24989711368122979023220606944547060,24990355211791360284353322327609611,751328401830199965595201289394025873053751355124289804,2852987183987613459930882397916924739916045,43242750948432238402841872903016719,180786690857339584946068513693184037136,271180037251692689122488069898568995095,2765985240045063569498546531779002930958616,289791500574972739693747890257252716831,2911758290802637286683556647204,271180767438245461506337321580575330598,289791500535351403257753963260164870441,95279745227666000440303154917741242827082730922335925530173093111844088634828235473538843230454355141877064990665179190551458599045242655019,40242836246231324739646833957540140,95279745227665322362052371317100870327783338850276378003776402427279955413383410236450584053181154796100706074826422890881950684000016240942,289791500822561956476607493682885169455,34887794776707811614253449079099697,4536095224758220198756466626866,180786690857339584946068533488420163891,41657524977320113908159717963498964063937754140983,3961659608259324773984574607674,42594189297145527381072347183255868,24014927631941330432354454138523966,4575714140242945341170752360767,329669314529129430118844100839923421505,2177964678688214697677821434996383518560578,377066327160342947470716371383301489725048491343755695886583430691442864129257658135626842034917594313407551795184231389558051139,329669314529127012267078770800868200772,44542568424457712653901311507501382,200727545010123037155373195676716568903,23447356888771741744569669006987594,41945152189828673927506035142103371,27099339509208760423651869536489805,24016036850396227171037260188619089,6394115465182778366983440114369988047107480247933957207435575650980125501177810822610491822812340483471268623623607343560149790524116215207366332754,2733473160643470340087429075283,999813279286761791826310117152228161210990778504024406,2693952182760441666778899550553,149534249306,371650956664013230948102281179897029366774200180912304138203587760554931887449795590626892022995446699936084586275240038329586012,2373977959347879584934389398718513078210911,26611551472501694331934218119287136,3941850149484205748954369036641,24502874109260193320881697697501539,337644682622684794872194714952821248356,22392612138036380899976930207600997,904041075565377921909525202536394733545949871776993639,26936099741556029352577140663914859,180786690877146625574670593901897978220,780531672905034320789932904786725490720657401436300498894102943346401697642891695759413623656296642442445795636978881825141215410936753942532464,1481004571746774251303190768474693575119217,368943271415848372686795236084756985279169045438787732319785981605929564045540385082961029203891184375289270998091067167246225779,32453915510862602248077773164024181,42837340469862738669863241236418939,5268800961895575607762986799486,43486615319706200879726026239840641,43812025250645402905723453286257030,370974035351972016382775519911033657913521904624854004225428422705012538636218333537336010458361989730341071201431938923956900231,373681720600136874644082565012735888092659050206275700099618344170456504757122264809835985464323063537076804805886434599571132808,45110475893359959425771834543509901,45434994447018386152554990564086158,138791063951,138792374672,138790015377,138790801810,138791981459,138792112532,41944676733798531495709248820711829,41944914447302065171209562179834262,5120248157181329974775091892631,139863953817,139865723290,139865788827,139867099548,42269195287456958222492404841288093,5159862238438462143571863867806,145239019935,145236660640,145236922785,145238233507,145238626724,145238757797,145238888870,145239282087,145239806376,145240068521,366235586167683514425488190976492569008499909018068912389823744829666999645641933045626942011073299086464617377366248687101120938,366235586167683514425488190983054755100031899857366036445596060140485597924636453810461054197930110568553537393636571491631993259,43893452030941640426186517068976556,146312958382,368943271415848372686795236078194799187637054599490608264013666295110965766545864318126917017034372893200350981820744362715353519,44218049870799285927118155486925232,140938351026,140939399603,140940448180,42593713841115384949275560861864373,142014190006,42918232394773811676058716882440631,5239090400952726481165407818168,143086883257,143085048250,143084982717,143085572542,143086948799,143087014336,143087407553,43242988661935772078342186262139330,144158790083,147384472005,147385389510,147386438087,147386044872,147385913801,147384340938,148457951692,148461097421,148459786702,374358641912178089209409326281599259545911345762334000012393509225998898008353726863126867028956520506671818190729735713943818703,44867086978116139380684467528077776,149531955665,149531693522,149534314963,149531890133,149533397462,377066327160342947470716371389863675816580482183052819942355746002261462408252178900460954221774405795496471811454554194088923607,150605697496,150606615001,150605435354,379774012408507805732023416485003719904185636925177391760773352156886830250161589408126817040878668120143285399638727065172283867,379774012408507805732023416491565905995717627764474515816545667467705428529156110172960929227735479602232205415909049869703156188,41864200768830801872999792976761309,15821586837742057048651522325516766,42269848960903835281478738002481631,42594367514562262008261894023057888,43243404621879115461828206064210401,43567923175537542188611362084786658,95715125482267576583578257244383515107,132933509403897990269499990891456270820,43243424431337890851080237217976805,43162037289307330768059620097659366,42513000181990477314493308056506855,8762595218031459531729805416698344,8762664557181212124314915003830761,42269611266746657269405941041074666,95713178291731974308605838146675282411,164834008103592057617981470024741032428,167492788613715547790515867301322297837,136919246339342239578329906315002253806,41865151564820039224544776565166575,43163225779453746131677400647471600,151543675336351048668060146665005781489,167501388513913947975489988836631712242,45191149885203199064922868645237235,43893333193531506056603218662593012,45110416416619516040888584421904885,44217990394058842542234905365320182,44542588233916488025066368329191927,3169281252668908110470863393272,273497366418037118975721896248112733172211792457877304089042003510337440780774630582462657921831364383489879527167995633603809785,274851209042119548106375418799510727692571985404594173810101248363560442709640976833861168638721460796721072760502285948787200506,26936753373896771997326899487871483,315466487764592422176544696950058550735812416567252767150609791905377208094869766751890833202583674356035855615785550194147430908,315466487764592422176544696950058550727664272661914822805536009151739695450663893177227088200039112558618330416732203369413841405,36672854840490146402280107889758718,196730287180676464602341805409119244799]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7793277860432467329169947818946584544108902670740370222047432250481082834556424305120142187000760117091407114135800465617113013923655421331874719256732527984591091692439416832087822836322710420159894214532721040093571908205393782413405967002821133109320285157423494176567524430745415563310394853116933977317867314361016919491364180121559880268016501198657212491363546427605233042640014243823543506461488079558384312879053503057081322998619843734817510594810890342399138725228103392732310759660159329332865656582085858901026575695136981664269199060117817267191217897587639531894271364567353460172302958044023950105856723844361823913859602607769703503311392599028599881841749938869901509883802381674106954531235572634955672239305227832783090718569528647180221772722155613486354152737604864196242297229210675994092166142959492492920391736378873344107397644157776934759145450989020083412975595600461488701076948671009545318648824335094907441572720013783355422136484788832804580920065915479607145084012928812467544284580247079534683562783438711401232195674167732857074675918805858593903662153276613753355295906054922952612315608269773188361325799421090945282157244342032321751289680850151508235508519957847764961030655732447340035264470439850011825144990429033099449749727057538230812517805210629521885852045485605700294287176016812676398664786214844921967546366107209205619149971871978415950475042389327127754693356939096191600187837881847510635026428699502338377633739263409295331555944517258503315940692530328453369892726874486551589100616707027525498449618277498809524591660898375961504987166275000042116739281423638773025692561127527781681121452625030686692268314480654541638807667267123436211632823278492933069869374638891630234927420091256374740241409790369456012564329715062176642345009581291884104723507928589938952343754895295298486280535593870361434439662539855819604942126130282852724127747237288952191490907679030319422854124463389113150014411297539789934624199436383595603123250719560683771129156353598248124557848106898623894702075223420021022532224595906437090291121838398326856506417744346192403684601731077458732919917766712737770068806575252002846134272343906519172910242573033559246685185904677772134268422122898643483619602166874899332357840702857507561122911705713026832682384861014010743963591871356515203936714367353991640211324560696586714142486820538824604070468289668433426524240285129317158373937369469330600662960009417313385941405202965427035950880401641605900890194621311551781408156227534466647743698671132873416056032263252271785506027529052384384893510587948058081384862889289340182229640456633145448600901183092393527347639050066617316980584032730814558261568531628290767121615307537446355231137714290101785212169363659635564507161117515611688481361187379030577269086840357918342853171655968317811330858025466901427206646359692424017857771908367610053432852330230717673132030693487203163414650774865427709746053344838339549063792573597155395331840179176193497207696195235363337713567691137563217081164348267168858169906516749246136682504822488510947047662215084089088200343064653253550045531714056997736287620793628861148534652333401381657690531768959525026314900569949376523434535637237242245624573052771609937782776040502322882447465349940287590394413463999508280725034129622332581413035994087863839384840568654505899614237846689986247518213498606671802143375353026299865561944252846326828230982920369007728796417410634761125711703277343836263707817577594216713289939700141032386309219937926274926475712139250203165333066452372327487382113232396908787151101702630436701527307050942674121992301127204067788676183989599307542167728244524278776450856316833882858697502841884694705471069471461322504091161173670222665853318256882678294101289951574699149281032106602168311216194301477708895008984673996128623173484126097623522513359606734335904550)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37159692081219339868212979138925057,32291636424574613711617968346075650,3169281252668872081673844429315,2852329912262680086762054226437,4417277155666058993050818908678,4417277155666058993050819432967,2674044787859293618926168248840,4753999269073784576075503768073,4516285764802221305012859179530,4516285765982939033117443494411,4516285765982939033116906623500,3307908780684068547398021353997,3307908780684086572792720855567,2931567749578026538715247284753,2931509719957967308410813944338,3248480404358026903089242706451,3248480404358026903088705835540,2753243933792595895187973280277,3882421773157893877671758270999,4516285765982939033117445460505,4575694797429831507103957062170,4516266421989107470946063880731,3565412400770423373424914338333,3288099321908733349558586053150,3288099321908679299764377227807,3684259481425906158219733635616,4753999269073820613670764810785,4753999269073820613670763237922,4575714142308998702819847901731,4753999269073820613668615754276,4892646137688395506226247963173,4971874301383395579727426818598,4714380351523042100809141457447,4734189810298395324043813130792,4833217761362263787724288037417,3406956073380423191238183490090,3307908780684086572791647113771,3307908780684086572792722690604,2674006099871630507778622296621,2931567749578026538715785073198,2931567749578026538715784155695,2931567748397308810611199840816,3248480404358026903089244672561,3248461060364195340917863092786,3248480403177309174984658391603,3248480404357900795702069695028,4496476307207549781085215986229,4476666848432160529054062219830,4476647504438383016675817689655,4476666848432160535651939324472,24014927634359182107612508970029625,3307929330356966659838521578042,2931530272877618485211369181755,24015403004544226548948421135438396,4549711394572603867728902718383357571207631423,35374939035030261663501614721929793,3211666669366701461346791100682493295813825091,354244615838900883189965544579389297221,24015403025096113056336511836394056,285803330275256584802972368094839116361,26936753373896771997313699174060620,91714892801540740355956259979051239932860737851985,372203474579307724337596985681841820243,3479275619725248328983523385117586881175982677,38944762012251852933385782236811864,38944762046103104066194100110496346,25962752096817538778957488199832155,212690516020761455292052988652118086236,38944762012252443301271329315492445,180788070724733333709302514493641986654,780531672905034320789932884612898167658117429728240214790654676614406071951374456341503116921837392226669330071534598172648261794004101264151135,370974035351974480511486923867631907951889714034876853552555348313515867864411561307422591677688968471874547247435353928648200800,3961659608259324773984574411363,3044564636991596387926853887441400419668162724060369452885204533312863964423938144182244671365260720534988780577199460740210668704356,370974035351974480511523651202462253883630202259068199924959589468537650028276465523088325066874835666002144435211070278910186086,106066052055253374378616006709090222466923001871917217854329448,904041075565377921909525232256628263597670611713036908,38944762046103104012139907586724461,95279745227665322444704549864949206004340548673583246101476367378490379440806376518496733093426619321825563638712282156793885854433101845104,372204367015233805325378681560091398770,38944762046106646003185838929744499,26611383109028836191610010159288953,334986226631124635565961729976810869370,204715715834672574343773432228915319420,2765985240045113081055488848927848138674813,265862475865002155865607695309296112255,12358966026938541789860325809543446170778965261523203789441,24015403004543931401038843736167042,116933333969600480352114218839570596634801348809349,2918337352985941592883281858904180409832070,8141586134879372922817173994998779313848241154857617166987,34887626399937359663633959152489100,196734181413226304626873256484921447053,4516285765982921018718397141647,3288099320875715681430851162768,43486476661956663344217073532375697,337644682622694467902191211262225814164,95279745227665322609968542062812005893371771660445653769215782653592712929511957967515993018081986926031137287521707851543544003231228203670,372204042546194121397460360335843201688,5546278479611812027280620458649,4753999269073712500858944393883,180786690887019922300633359198328099485,24014927634359181999515117696553631,1644360053834124851057981014944960557257376,334986226631124635566177929147203719841,302604982835809345284772631093052345890308978693956183402132905702552394083394068906711641557844876110263797688955923114697527970,353595011675925481313622101479824364195,40891873363221060705815666282468005,337644682622694467901488632115015619238,341258444614200906683808091031364788934652587824747176,2373973971095984761285114265297955621311145,24015403004543931401038843735184042,26449272401930183902095359579624109,337644682622678750243096641806947717806,2700651025271695116664775025046064295482032,116933333969579877318179552643540587625367003468468,196731666394435451819740687025761981110,107672989922924603427946649144337168615704443799778809363174074,2765985240045063563448456260643141984326331,334986226591506925170187436274468262588,265862475864986437616253205729169937086,3248480404210543035688134415039,24015403004544226548948421134521024,180786690857339584945564070951157764801,180786690877151461277949113992590136002,200727545010072261828227523482348884676,3248480403915305045320213467846,348928272010818129802198241841128772296,200727545010089187232423986059018801865,25962128096456232452716146101064394,334986226591504507318584238012697940683,23366871025125746707152700604682957,341258444614200919313745958197302217302307576102359759,200727545178486508242626088821712163537,329669314529127008725411999445253886674,25962742118343085810045331792990931,334986226591506929154738201590283113172,334986226591503298392206174830169166549,105262583033126436868710354743594405083021400642180742354637526,3049094187148236516265884678856758157972183,329669314647975300667681443332700508888,329669314647975300667699457731209990873,329669314647975300668005695901285225179,862311080207371770828475226045567417779263266879826537581291836127,204715715527663444600999124053932511968,11330096293040006539402480719477573655202960097,3248480404358008888690196353763,780531672905034320789933025845698597434837243592821883507033080121425309106834562847813933933430854961515552950731599307798165694428379646890725,265862476172014912385984982352971141863,2814859607345103689718300023759741516878568,5358087406120805716087221326569,271182714529760371142857923549102609131,271182714529760371142984030935738749677,1030085803425866628615685378800,11683460271360928952060639893885683,366247567827295360295303209088772917447590303792220231243733579532842085378623648493945847724945067683455625745464925509392634612,138253991962742876746046859520825103094,371650956664013230948102281179897029366774200180964182613236833789979043778321749763824439427008763191667018741373287305597522680,13812289353707893569976247273140877959650329888609297492730189519663897529989493758717022827174127465489133631522620496281064743352382105831952454394,225985959905795665316196373805097718526,6394115464438041155911131347596823181409662795801350562042117669568266224513143477744679901710029969044149495990026017170725829567464899879544918783,271182714559505990934475874395163988739,354245183993966258135752028319805182725,4282233123276535247531950838859133605558686470,41297402677987046171928926058320648,334986226591504507170451836862151267081,289791500574969112473386972039515607820,289791500574969112473386983034631885581,40972884085638270274463645753283343,289791500535351403996074101564446774033,79197344530,5013511306611747645603279692795396402619359028661251016380180072299323481799804971887351317153311679184014997625673716501,329669314608361218967827416766899294999,180786690877151461277913056608269046553,2765985240045132897769147393483157471630106,329669314647975300667573350337057657629,379774012408507805732023416486918265203935206771165649269230319410549154215293890467564533219452961332682313863203889264134820639,181245383063859461870383145730450198027520330601251,993845963730354090201080174089524756296421469681980196,25962128096456232452716146101064485,35374939035030409237454178627523366,27098557110553816461373319265325864,1644360053833817841928238240636792017687337,95279745227665322362052363929224598415884918957770131968075423996537218312187928549000392028168698685152389340953207208288817824376979297071,291120891097433160043116065561255809843,2700651024622568841397317967286723029668660,25962752021862809743218582783791926,26936109645077081469344695127151415,265862475865004573717246933364547752760,6394115464438041155911131347596819488373532348176476595960279223239811535367447520184469991116211210284946014077471348768918384913477620149665239867,22068856289649154070303106226590527,24015095995414188626730668753359680,4152127990820226573958276153550868164364326363594021326639509989856066,196730287160863379197067657675628843844,353584951561122601090581810463697343302,212690515396836048714762486215435359047,38509092744701223410222741326911444180623080158925149268253907367155724542317369772583497974591941218159564364299733521503049,350936555684355638941192705867319153483,13470597561009150779882697690729843553583010636,27098557110553226165562959485932365,40891873363218994148022263297610576,26936099727048771907200412662764370,196730287180676464602305767809564775251,289791906767859638938543304787067802453,57868744179562830861597193530148325863003932300853175597429772981887112023,204721639615668693855384491907104248665,180786690887050145888953636101090939739,3049095516376232303599166139747339716334429,2341309521597240974910751986740209737208671,3307908780684068547398826660705,351586159847331051444157930458828608354,11630828274861820215352620117939685559237909213072997968902698621634677138997969033813242233920047358502075403536258234725802849834472293,95279745238762771591297389781027854190871713297940571235875806928538490351973511871383338281030631246982146662923376414243517134441073972070,227315350279731086245170045999448265576,354245183993957793293813470082250150762,36997502145959058920225662143009644,180786690570106061398862620982075691885,359053624936848659371365232,25962128092829455029901055595910003,2703702151933648721566110946164,4408296491435128444902673636771629513011685300239128518902966998500580113184880480367833047580389932531398784549788947319,162184233775764140360870569237741704057,334986226591504511303098972332470571898,324266464821128211375228991906670187323406143345329750395652277426104123050625519086711441605533466564149666524591888519611388797,329669314608361220001169399044191556480,22068687851210498055109441380160385,334986226591490000208712833665045631874,36997412994932974555168432090944387,334986226591490000208748862462601466756,266051231985583758757127522213510052380425522505466165044796650608240253172196475963127866790513568237242474012549908689374516101,26449272401929003310474641363014535,24015403025096113056336511299523464,40242836246231619959596413208761226,2700651024622568841394661654154507363718027,271179956122054274515806374113321948045,269412849394183482057630422354510742272736904391791503,95279745227665322362052366391850022386517725633103918872835468528020511846049141938777695850258289082779878934624381965146593842845104313232,11630828274861489546148969304363809387693664452974505706043581671982524945392191164478320991178349422292271789823028135694696417935332241,40891873363221060201375107441267602,2901971893439053865579837921443282954589075,112497825749077833014131803464053098886557636612058702289572757,329669314529122176121204561909292471190,334986226591490001536878406972133348247,38944762031595994230822947792098200,334986226631124635566015729183552705433,116933333969600480352173641170382078465030152786842,289792230989302851790598324310127547291,329668097535028352350492895297073058716,33103031856013376667005101714084765,27748455833809861944499745350947743,5387822154583283352093532558241,196734181581587358895504584101256008610,329669314529127012267511116365095768996,334986226631124635566177858770138043302,271180767418438420582623331999615292327,38944762012252443103079945596605352,3050580465614582504431130121130,334986226591506928859320080425771865004,6794624082069071378408971651600285636096213562630155426063444928631729,1595459957349382108992000183049648198050710214917854130,271180036964489387983389212711083316147,2700651025596213663072303165292473866523574,334986226631124636893911086512998192055,3039019297603374944350101027112042167140023202776381816469592321073716701874128490503299403670739422559861528697674968596236529144760,329669314647984973402295840677543023546,38782482925964897216424686163694523,271182714549567412066698020513477563325,181244045019147550032994653586468395410291643913154,34888101777375073651259213396513731,55661182876506036890938361972925225726295194144375898094568521934838698950,265862475835275876673440246468148990920,271180036974392908297564157524103140297,33103031854804450847390472539378635,33103021987555305858152680596968397,271179956003212031039557772898600752078,14011627022125385546571314165781977339761623637060246982940545555087954842720543629651582889213936129854358901461375035825457460909005265641874232275,25962762000337853134059480454009812,904041075565377901303327152559369785599844058889720789,25962128094038380849515685307487190,184965919967432173286289282420018163091987484265746483268026995815397598445841395931907739464339461965521483985239262090565052622225698558938,112938370087882077293833118659938805886170484574428791771022184014348764028427452430897715145874321327809758517119084945228266037597765505122004426134496,43833175063368401720289,136649413602,25123010547578067860309703443267805686598443568804956705256228991824225731800153234468681967398210032138767140427706752254369477465052139,36673023200336669877675822262916076,271180037271470711399096540311254209518,1617090934604280951630382024084050654893048,5578428951564366546980112336499619214727945215624220996571143143661283120251599971961005198965274486252068781768187155451,200727545178482882498184913062997464060,271182714648602611815201425556213863421,1673782367833310240766460572512744443670272795013992841397467656927023782757535124096781249936291209924280747647131666517359579468840570844189695]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 113269817183586249853624195183773212697111532753870597720562393002685214354204858510301384965186101420409438505781223856124180247432662465231869534535827444961086153749635528388282075501140900386191865231038919435880258729712755038017365071778367828653815107867508394927864138010607725871393016943186665680869487340424192644795171804695116648107491382525373573472524044550250508191392725452410572368118813260773687405574454747063701961630375759838643331598943180140723344981532590195264826889680360561579522085659153484361996637450594568898822630279486710718620262634034184317764608004745952031505129366451935878376020894884517592954861618594239843126419030271738144833890486072342185988427224206526220780017697947919105396672868144220434606405293650659913363578059886821921775438495167558674609333300797935792409571396755575402838180079639726642149104509551192353934706468145709758615945669418913422404403892204578780823268498493776969510220491347821488046586375683559344705593554424120277351303944351747502244086702738171363479141293445510395469126771486611745172074152498070435138444422602697460543310914980428507623057227467658592204752583608671965728256710367017544440847372173172577230992003083400712050841961518983701229183929651646900467533432028081336381921476612323111484443753534626928898556341433987885742219657675924000151721005337002876934354642354034184794445237972707550043593022326357352010582831738053804390973344637724692441542816328576469113365100401488435818407055567359183812714185072661598683582760725745682705983013932380429010148261533833641492701559754141042539092467603858350467599247243148251290248212388049880407650823484059103681904055160370397657643989957740945972955223193802431822287846743247403226702166505124240316811569421253432642913294723292912049845520010802306947877497943578456142568297109742537216015858175457595803607133481394805629428378896013617383450471255133176164390740067278293579109518151194711287043711733569092073415002386606703093127776245632375522632591190332052186897288191956898891630269706860249770338223870163702448967123591037390622714079544396328669238729390320888369228159574377455762660290805439732071798927954179000641426190654577488743491955309864569610642689734360943843858638007297562926560728873147748092016854316898932825904013329667203629463102652566426618565064193190897025197212130328566636952752022414838100291673963647743732373942251170822034488754649056827159269770851933422579856493935539732563413478319798180163602432464868196244307005446548252774373824711674590469537332890056127894675562892502666905912486799961230389104805681863428858215819659053930404168424721126504001756942447325696726575730906210702427098392134442034788778223625781050101772097086029913203940175070710079865934158428862930485421028073051946493783967452275919603919948109945027799431422873351141050767746883376271827489976114557318023555385181470734208848460488256248405879783150685013111908005754445969171228103561707609024419951156833695798779504038595461439155714149702168584480402556957433495860262613895221493488937291444005056867817534303438542774347580956103151771794622019792713372327700183400391621116737195876669719434215129237213093827733246656117487063865911090298557714788080604184221874553681483538772933179463289008093603253601885255190616703209205238399726664808329224486036192236770259229952504407586864193231565802267670395753097944173026532935023833906391626262297258231556183473599587321389955205860072580607558488750694505303742573675382055400380535162048504570911350473114125202073368800404430930526198890677316482844256248335779947298712131512731951285097831714552707776892231135076636989802474859384072752004196940347664225683756681098942890589222298030028215515459394730715709585333611828238474206587742484374448459524313210445783444458354226964601078144560912423520723162086639812682520194669796218050920381829218439985285074969037513087335079415843081250725684759668252883250196481523252012206447586357541733215060511149138658453458078474512990951879052586803638223479378931783724742338250572480869412348182420428324772474649677808190)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [359086538053597608091554822,271182714549567408672370972777689912332,927990703253169466154378442547320940739615716728247311,612000891920379351269931603113993156698434953409051724713819842801316265354717690631692957819779537111111861371245584,38509092744701223410222741326911444181617726631744722552564671863449366222518282074178193409472869171945883358324800272569361,1426203646406363384273394832402,21905774902143333542426947486848019,23853123972658047252902510973785108,21905457970150020451226353882207253,203386325559850936588295129537867518998,36835133924361464179372770690438167,36835133924360283479665662222242840,36672854840491327065958419338990617,36672844918835944825018471076172826,36672854840491327065965033857061915,36673023200336669877675805619885091,5159836853209985630387390551076,1931268673553949631215481033765,5268813058533514346204580942886,5110356733504985671017493042215,5199430377267353556949168985128,5110298694438806177156432041001,5437327665273008792122359419946,5516497788721093635854842369067,5358072899601013922925197595693,5159816296010221388152397009966,5318272621038750063339484910639,5278658539781617894542712935472,2693952182761000181303219721265,1419778842146218288006911635490684271666993275052037866569056527365636215677560882888112293107549997101822340563444456432471784920114,197398795728060430382278419822793561139,11683816870639157026141793046500404,11683341414609014684498372260434997,16226640818596233474598515771610166,20445897059669336607606599421465655,11630828274861489576412175544776856188155032929704810432712655409058363494140007099377440553311271517004354557270775116812999286765753400,265862475855098635551324661907005346873,11630828274861489556238348372186182373576026217441332934209308817859348175694501551401456675789864338756603867718843269309378907273794618,35374988619123491063346348387079227,41657524977319446616675792362226858838780171883582,95279745227665322362052371319055004569682280712014390076542124038259262846944543124079042890878502122749514466196203067883348333189425894463,41657524977319448158416254658033963592196535981122,32887310717063413337113088666322112093838343509059,1710350100767953878022631628446861686158848855021555887860374459696327383714806107156295230016606850927443314977255304169531142473079286789149764,122047519106602082881585457265569086092315010896965,13731926382360396385415947527518626607452636124319827104838,538122130302139702746908402926223880813900490842120472607627476542050883933917244149895287332267254985471815950898249,43829788191502278693962,330041766593454182076879947,37159692092101738298115086899844172,26773830569670458164952863059579981,8762595218031459423623622881809486,43162017529416284924488251405866063,41945072953197184699051416328705104,42269591506855611425834572349281361,42918628614172464879400884390433874,43893452080509369971880380652950611,11630828274861489546148969003750356549890599097732308727363563087075535226544957520083587879104521884162935170960812204689025488727938132,91714892801540740355956259979051239862490114397269,2756206988803031642530698812306197927772812309845932081946774826607065748259487131671158343311728380652400865474365469883933286044758,993845969037969559076463646693601009167681156938830935,105262583033126436868710354741890553928132723007791325388051544,1604372926958157698836743419768482128931013011853153369,7064055660269212803287096210025176403046366344343773607430359682978906,4753999269073820613670762746972,212686946306767692283865410328463414365,135576196190,135575671903,108521135589657365812252031733120960210839166620910,24544285404007522535963947632350443557645014605429913658486173164130413243510127954186210259306489740378649670248990523888916,24544285404007522535963947632350443557645014605429913658486173164130413243510128043454531250052850346343484423145179299550590,2221506863867554576318773573476815794345343,24544285404007522535963947632517325712863899134181718619931536878518921449960136696920568794440473510137055647339062673642978,1625083579478505282568118953884082104782899652855984501303917329268258440864060053047968307978676530169340722265792576195449687060185734023583231]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 373572730118698008600648519694284780883258884406411977591930387156809093805275273131357137673640268938811934954342580932881660318344760809294845470809961443298661690543123814281688291762400047916772677756184747806282807278976606518527653186574314092774889833893018783189053492927378197570058116297714713335541894470267151257082593211216583128471196932297841326519680798687752407168273320303731363607183866268607445614995550561010863762626849420300000276127484686853877678938944365926161859912267101228674774167444144572657323825240533392219876533177303257355868923681706618015963749242492299933169687823977178344519152561690197331033891866701424413466217130449212012530568008242647094941617079646918422730650431905400213259630284823916731583577486808736781382753650576660699187535991833568603982005221229825809772979084161697864140408388678770125836709749761847347190223169928127892231060526348428263053712961920008577281725195631700233950855517986435079040817231946681622301551897160110059245109688409035236552317317222446804124561396839169436905167662035848274398768472557266804996912700319203995624532185313504581874141550097802800488051288968373157515335545532493579406202753084983285138592116290653785300742084292667354652056011432980408600725124090811701859308495845984087771717284416771851942534381245021633038181637158838165701100813915790941249990731082365223953689460324423638257647542162413996504761397865581082881126220279660239639673129856840994545585197144101980338874634685194533041833938918918198603906425989447320625538496846100362612718048145004538133938076185586972069589010872646619074602752192608523312534379386622655690965720045621196735697046875985021015747155403454454624132223775581733986605576799939049980708652557747162900613371337218425746495824475856410723569335485309247283817135442862525420849396420246013255137914274725814613485259852723887002006297370999940546382808609321583351910281892387156063959886466352896304957611940259819857851844032095613103806074047670154472290323508716788984584461451658386290413673875395976264175636261379110370012076055152947827653570858981725711121602097999879610069215182455284045148671023986295756967929472423228328235141200220368630817260325248794745213483725503130431882285195049195695778926821480654682778481307766762961380649578652689838730907547452685385246157413179024899806683816788421175570042090194681857188634066362175013227693671039317408109812846722073223857482624166605044697475256711833996711992520198180644789741022672108096349921409341313202327973424366903072487094069269767940878499628853493900159989942137817878155945933684317536359474769434718628937465123883250751909638701941074659505437309052459159786135116331234984992540004734850681182208670531959244736730079082296313822834848273945440665834882779616003740509325809737583263011594711229241516388386578790682459369468471440079536519124630912419643162709611485586930935698585990601230878893767247499436994588020930417438164378486195272543423007182705084839680257340183756573193768798031877275714330464508355093276664501934539973718444396)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2996128589356387028315911576214653754595338696951893757139425435074513335389419916282496369544249235886065633575315805806,1710424529144193231493709504401935657988896840734172141226359256284265736021294376284347861441512841980643076677832974126105190366098685771748977,38944762041267400859782167568881267,1649481532660700638230590649612304838200748056527335968395453766721070193526063975017775523185837705304557267887856551399419117454668365100586613,43893570916712940227541026560743030,25962742118342495460176383590798968,25962742118342495460176383590798969,204715715834678618530095582416776861308,6686856682335079507896354508159535910949128147187002248253572974679681,167496845283880539923406482263973074565,271180036964489387983281088936362645129,38944762046105465411565119639393931,271180036964461581656322210144965105293,180786690887057399443330880924664698510,289786876145961771415217476801295685265,13470597561010530449222962916114244550649124501,334986226631124635565961692585094026902,2177945404801116451703865372547618703939223,221990000487332983114065453589663159960,37159692092101738279995128829875865,4714380351523042100796253968026,36672854840491326939714692990801563,36672844918835354475021980060259996,36672854840489556052283616873846429,36672854840491326993900825030858398,1419778842146177923113887634313692769570113019058896183565661240086666418226127037514997084843153738593878343178688730304220904920735,1419778842146177924345501510276631675878993120992617813325697499631482885149996698763397504413554062908327499069136355042024233211552,173312846941677037110218705502319274457082886382433857657372167105165102828137275068703604338262183389208602741523373311540696737,36673023200336669751432079271696034,2177945402042579981707936028535229224818340,2765985240045063563446242651354296838133413,350923493198474048044319940170211464879,32291804823107943934244923040175792,4516285765540217175348414256818,23728934877907250036687133182407866278515840694,2945645024209743391921505360633304877962935,328339924254255804863683548356645459644,343610791872621556206735088097146541758,329668097535028352202810854116779628224,38944762046103104012139896580642498,13069553015743260726737387837074363559025573793081759733452,1644360048722482245037565271371319787951821,271180036954583449817358817478283368143,334986226591489999765774803113902610129,43242859928263158348328525875025618,200727545010072261237931713122569492181,1644360048722650625435827788332897313265366,2874765255470553521592538372792557905450711,33103358707245695955364507380618968,110691510305380981059995718525051459433215837628279607178423784061246546065447579209742702103401219154081165998315147643322465245734655697981545165985499,329669314529125799799033938462285240029,40891873363220765341770689896257247,6670228798411354295501745248249089763760267745608138331872,11062487347334487942603347811156493484757685985,11630828276216158631415336324465576379767133932366883915471060903060977477092722291459008324015255296697964039902465676659441247530882786,38944762012252443301271327436412646,41070684623763436712782067244180935440615637019253830789640365540152756168996342940290095676331771378327374537202981750806248,334986226591504508646749811319785658089,329669314529127012709926804134576002794,13732668690003615919140289511138450768788008045973467829995,2373971310124390039708249346681830655825645,334986226631124637189058998297473849071,291120647708510662520489239448689252081,291120647708517916223070978194240378610,40288013329350044784371,13069553010992086858735293219711524084501596432453188294390,2297891170954439507351533885179,44715231907040337172220,371650956664013230948102281181811574666523770026900561646660555014217255852582096650064608201569739912475113049840402237292123902,41731740592553685311733982552213706480444041702218112008925014335427161960232654286115284886771486663174965749228005109110528,190364379786527528689797573576860951731489330009858,26611551462829402259233055093004037,7405832655303098032871490018054757833580408507662072026888,38944762031595994212790944479876873,13247208934284346372990160887819479571677419274,13203413297007906303178058702119973058015172364,904041075565377921906117698301859367216473538402981647,334986226591490000060922708293792306960,11330145295695090796410666288185233365271648017,45600675622578395649813,5199528304981397055158117111574,4753999269073784573876480513816,38944762041267400769710189517477658,45284916424801572328062368636185482668263057690769742073095542511420325413148822369818056004028560495072646540286842527389467,289791500822561956476607513468725761820,204715715834702797636837746145348458272,36749247195018736310051,555406625929409567760572181243700776638247,1243972044783799527246691038925699525669968656594136802282871227855774767348809815904672261624118810827470140903310295713954577524238352163903280,47371563053654512604979,370207522650437814187655836135850776372,14317644713116546094325340235775747834618419002,203391599669690787708135267567518455612,271180767438245461506337321547289237309,170160737931838063761898875665986885442,271179956003210821818590253090073220935,33103031854804450847416890883315528,2248360270018290800717692245835,10190618990868885727204892990879330514288383234819168684301281098169548076661059350993419903281762930495058009456690808917706912549537083955305617228,33103031852386599208192030580414286,3111108709650516130699139795899762343429370566736153047424024790169696855877074756702338738229447051590393700182671461463789857249107,304684876063257553715074900,1742413215967266643957975469385795360528213,2099763927886437872923593250649,11630828274861489546148969304363809387693664452974505706102875363303305336244050228637652623367744587486876561463389443068123496702908250,330042799611146500409759579,3179084428597937832759425865564,42593902049109999750702932603082589,2703769857682865580741826778975,1030085804606584363324050347873,1030085804606584363324050347880,2416733410593332912086616512362,552514816676287322310940523,11195665625187754118371030811754408379378931565,1121691655723394577966084030248922668898160,4753999269073694484289868011377,34888131550802225155689387042215794,40891804031323239267053499924092787,1481069051069654847481852208435033685628788,93547390322090060801171575128233313952622815483765,92082364753159985201872000849689491395907713013622,208782971285150619875809524956892295673687604372748521467330866660339535244408153529967071173367317921609206782832758395974589698268500957047,23773378450699958707557758138436855767389804408,4549891071638355204385110300131858758770988922,12848960464113831284714535611809212740503681601742701696892,13786422129868417638407363117668311265401633779818786308929469501533869474821646382759195590618179352219946299459202546667543767700315051329992103805,862279341636206232347701370719063149381225452613997555250033399678,592299888822182111663792083063921349795885132339010461776056379972888751369725908740589903432734013991580929437570943,503645374880294533436164242838598218734455718980463206773172719813335877383857184864907804359242953799766016459380608,2060145019929749903983484868481,41070684623763436712782067243847142651461636869578969458261952009306313328298480542294850389934628732214452328817251735148418,5278679097571677947133996210051,14318200083846341834907335207573727594965735300,4415972265571236923769334239126186433024464773,4549891071638355204385111628441567045143861126,93547390251300693115780874041167889479332961851272,204715715834671364975213941032007899017,220665883629064880959728941110247462795,93547390294870793949459634688750618806789507585936,13731926382360396385415947527508707368446312877937839839121,980554908393378670689491457940,26773761234146154865581165746689942,265862475865002155865607695309296080791,13143681514011552953858130199951982725437948920181880723356,2700651025596213663072302714928105566771101,40323965899151417600968309668091806,341258444614200913996833975057638725687079334980982687,26936109643867417779956117622101921,170160737931876750716958757614394218403,271180767438244252285369801768826574758,40323965899153779000393532726843303,170160737931876753372785439497653589930,6686856682335079507896354508159535910949128147186854674300983298267051,8032388858218151860399957738624941,24577654144087354164622125142196141522655830706107768128462896271549664264017829526743650732550044090517557214367282336214300499325851566,11419293812695958807772810829384171085278648242,36541956938209240966662420811063165305217582471091,36541956938209240966662420811506031286971317458868,1069699889406013868998261839799,1677031144117637729024191920768487007295416,200727545178449032575235703445299697593,274851209042119548106375418801972452788144941697121332678926010300731068883184957079473946818948704078715521782598998465915754426,1649435014982345719389595492888603313043860778272587045552483057914046442220677436999474924172087798653678574963452385710413964262910316475684796,2534393413273366453764425677592669189635568562117911614394075668061765923366197992194673132292709654797388649179763201425378497370050,1372162074978206872122237439665054342191044,138253991962742876746082888319190013894,11630828274861489546148971860018580778707207535108060893706926814356215064734503657548042899270478867710566232460807624335392086056605639,106066052055253374378616006709414770746860620748134792890226632,1365027924599411942807367701611808677928285513337018313,370205900027974678770231356408006350794,200727544960600605341167975760772143052,271177440786321753299694869087009904589,41070684623763436712782067243379887330257789110915398581259146382883951415482561814866826257768457509737205012569483336849358,44542310872472918786137769783334863,468105685358109374811906666133366941349651954812719038731270313687861417504686271141279929850454360305544636149451410658317650990072691952500844377608693980879254558684,24015393153007870083274670648596446,203392248152229987231941278001677834209,33103031856012343342865699922679779,11148290562905389444755071334567347687082192744545312279981292008551368965725426021341655776466922,41657524960963959850114272443703956408225908234219,904041075565377917919813003941515477843854705743402990,7171852666432389587144101407626773253794151664437943007330940351518705,1372155425592685792335941277544860478904307,117289297941753808122604195304301689788881946384380,23417530250390718013638052500141743274438334463]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 31482578608892275580130542724213740849857374204667217074036631926062787821944828559018159194275675124893749359355467403761777281370105542065758243051167237126145802196462255225124722143152337166833392716657941447969678789297505332465680091653053248872750251349074662166034151389238967377503337771681590877153809276828307180952441101857906445232091058315531822395960837547528145940797712109215776724510835014091992368185771245515814105540236989307102325269684351713583569784107023408769344511595890242598810169329578114621831179126350589498965925469780744207888139322812678414124274067594823369344764106556720964948015551954268422834684533078674574653602390832694538433969729838920169475599711048796128788415563098694805181250131773128919102407546829572074342282718398719747148241099531780920899917379835482768688916229273878500536498884294285292172177382092250684072527339697206499273115245289354490087234280977172909173526601492939790656600719270668884620669165063791763568894711024309732316833247871189814210526209750997042792043864886781661658762700766897868542168985419171972172874154731830843652288181550246390307556516599193431513517996729954248513979548484931072662151080138543865008504585273943466437989649466690888621488474629307873714633050877107447996968845607978840488707166276530063069851371715281025224897019759340036984787294412344146705569484029848738506423186896025879475538075774384791885046674186964444412753400155629552450467183614969270434099502073944413378343646191309473404871331881602918715775579863796411990736747693285642065778546920879303341192174444871958269039684690233936508288299212883305103932154443089154171302189363078843666432496482857382376082993569613124820217164854802264396835013637079171331811874163468132787857751094382263770468300141091786282501440358424104230426112768363720102775155782611935628690711578938373843596636870526081309498423182752843840552063535163988305907029259753057926637912977295620026723443245439404180230912148648195409628334270417314374348890602012240455431534355104302335048910016683347291832326749239310716469066857040157605989667569026080828772417055033072714618964289951562133315830633548158197311647760009847551769996165379594487679502094598406777452927146829311198864112344868870362941284372157442466809748207402725056818306069277480743784254193551991369246659899171603794600392298591154226425615877061844151406468245994946123304201506230579300997156383419026196465888540933864791042067286848854487618619935134067085696573138387849404470950304237029173386499241600664865999669147715336061103066854479441038904717470120928673420750351732009661800615591721463196413529977656905213945769957180743852635516716814829533085003124264147794573633592855648350360545200920062869712075154946877610826977899451504347912927648648995220707643938986565407449641259810555290821124777466934945697304824656320757660379377561877677635593618977185254003092437543928688883282764074174009988867633902025068933679938928812924662243220510591850441656271693785585701730961113222159404622960352891331031832441411986179609232255407882150993090642999674721645836360521111003636184735546518523202067253519590973401823918883806053712207603469887584421574977087682543411556043461259328447053074974101079809679102782841996296850742429782653506541338664512786669355723344051808504384269252042622395918045463096331074063086515487995777035897264491798138671768481628046429664899574693033773642627819203734753241937008769797268669523672485836429317952052091197197316244483820278945134737009810584209919183320194863028065139571575007318950550692644020441951217295565211204392784117566363383080591581218604038074672642541253506950772253966689372048)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [187946004175557140379933445237674948883804423781358445468975602098115321079145846291206910439405739319949355389989592066761176579911618500622,1747759360905455940992497831110471768446995,177735384003760520365056612203318711447033788479850412985051879448,13634588975388199043094391367419139333993302822670820972572,3288099321908715335158465959966,33103031854804450847416860818053151,12588280403805138494891876037459267680375841603342791858432324875403848528510972839846919945304344105341730831679109755758954701051083087304145868835,2765985240045113087100117946989998895929380,26936109663210968817620531005495333,43162116570670403235581058788661288,421297581200316863854654466485254807822108930645404533480750356533,212686783433461723105002918148238743606,546329209269126762632302446688593689638892361587204096438724302906,12359349150823758251175243802702268777017177543594777122876,46028604389690301204921432054426718239328854259282081477373937401867218986627981961964580942332203318866546509405017274947646,220665883638968400831200044745595852865,66694598775210439058935096118891059618523717060725471172630596,3307908780684068553995091122245,204715715527662235232439632857025091654,3248459852176353591022632310856,319035490681705644058152446715694684235,38944762046103104012137697557387342,720722056828305371422440727936663496266081109645319208449236925679134874810015138585466257593251283830358233297956000826629658033685354372037729019221874772,95279745227665322362052349153472146320833995164853473098716413259680712992939612394761538336860932789440671539931503158411930980281516922965,45892435906491849286938297263499033823268799372553995709412997575814396196691094992167614069561908551402613022187947019480973622957472023582495313311251276864002135,333656836316633305817552518644018419800,2373975297808347677849115158994580443404378,4753999269073784576075235334235,101244649692680533718027787256018990484492120471460200922093661,3387302585072822131430645241952,780531672905034320789933025829690329725201111861464088606937077960216532714230951827738133554574244062870390707719833533321740970692563060234338,26936109645077081505382295755167843,204715715834702797046487874998929102949,106868932620058592285278143606612802948402671092047824969373798,356243407552692432836389369606797596776,25513157709174282682218376104739414928141933905928956340705388,41657524977320113908397455652190544285908984764526,26611551471292768440255411527096431,780531672905034320789933025829690329761921728003094551030531942085969997888645215032377398716070788134774739364534837117702363040083674258315378,3248480404210452950499029424244,12359444931795062369239527619823125606144426363465664960636,24990355174315397746062768710391935,27098319412768532356438579984406657,26936753373896624423361109497649283,26936753373896624423361113792878725,58310428936445423040154049608007468084591563497910186502351066922830076040,271180767448148981820602349378037618825,12163321420428110762377733169304316075284819795064770697355,167499604147192101635728553459038296205,11419353720339873590421254033359399362200246417,33103358709663842742498945082857620,1393964077190213206494191677824348858914966,40242836246231324307233082829150361,27099666325380164799737965071243418,167499441600669652384758456731550357659,27098557082746899278730761104464028,3307929331389984325761059297438,206045106109547404244964898648519022751,28272950386335763713249785001872657430180701825743467384944733115773130926,26936109630568790988305223232166063,506646052782286946726517082553632365956100771325606827437520147064906837399730,1372173368547531015485359085742371956627636,1372138144005989349305321494051167874193591,11240931387975250755116848681095684807896373434,196734181541973276900448600354816366780,12163321493503861743846273354801180125422051431467810461888,2700651024622628291536079631347262885894337,766339856143130662630279236100789585550371967302113481,52380593884676805926684627289174334457518919722595685653978949907144134118176505907358061719869602351262799282736712395353598245845495009994420481267917,6471137617292096751133777456745589411463418167251852678410321908865235,40242836246230291163457577316522197,239270775907220673535630146328847620310,175401428183101427229613827673078337083423846734041,37159692092102181001852897859115226,167494411364963138232654005156729723100,112543654968936352920353586962009383450412436822238,289786876145964189709578563828674336991,36186334530543126292360011998664928,221991055301402318554586568375545567457,32453915510861569230414072198469859,11770990589345520778161374528340066532639024062190127061222,766339855786280611877146597651992886890526511499483385,51428197189678519258094462420809054953802602506884388331362614,334986226591503298392764623382986365273,2582562669392993130874151119086554591940719066505570593333538433567309482699477595609892859371027235530105339448674851262,21156353387667399728107606951657186044873024665293644786495189852484955771660795691650436564112738041959844468608626210216435,18879493707631511806275590441442481870909231253647121427105416236686292709606389173313015245739879231790639530718765149893728112746018184039835275313290676323780153191177693056570858551261879645055044775695898203266506989607423]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 60313280244374470900499495788477394108361730253479178667729384428743618214716310275394615220530174696441105445425553675009671053685171030622457020852699578024887464117877473888631978804366361229504481429040990290979406380927583383885436445543520445376817552588286426486352934266691770855611731170189970444554005711174146162577945866678980090352196122582629735191996400520464598826150616950156957145110631417777357321378058541002989458809428362570599191435152413678885884627561599966596358317324057724356565288075857742305264190461472150324668525517942556455056004305624878963902088884930990613430658853408499944275491886869444869825865517247131481314876286650646574707002372581446457294395099440593870151900776770532468069066929983300971682035615264192365458315320709480489355554552831520971499731974564941975256163266420637093211299523058274571032797273896088481294801771583451706218601274708894515377531852476801637702581999324445931611835172504792154457342415362030876550663619346601384561468646650293808939625443547636224050199232291998499725304562912668075597896868934796574701843603497995074011215657704840541079027080729879661826204250916727914600540132507595120052796739924992392732060741928938221620486224413485038354538466488261885738010217019337195019932003428775426892497383338600177590562284719864031149112706641970152697201175368677353673448553822289111173995684010262465292454723430647571350893644897098634507493376163565384978893148060375368546332814904716535824015297297099652798558154742740523327672806839259124062543280688719283630996710021376601603123324593699353370426958407089849875760421101038163067331926152531774315468339154952607858468602771255907063584072502165323667426890567805092343392328404093651654234292373604386655167645916865042242035294950193254992673670931281039283181754963090908668315365784868997730233298073343256894459573967918336611364400139691706110347474306185728438792547035893944075955786828896303768731504657127448359377842355553738918002332655746842933913040502175546794643237799827997779791944134464001722335475748503347252735714965924038885965589160486279164571202582159821618417156938734440030654434969777790859165561306811120862909152135003485059530980376754206360838384645219991399414671771179196778980664998558495059190196271157745146142681055521330355939296112458845745299401786620584939259127548893192646029192174640333407948071675308533551390936409728075914264856653468975428311675052273042782730738931344108565187093658131987116466437814364771517996233281672953621994950834169683222735489335520630152365469987416313735520075032494847824530734852898636570705075575807201094210936687837833874325300656053413249055023346471547580090047953949135055621539866206011081621410422992568165798721452421955301998903623184520744261331553487119774182432478544698617012947372736125044345819612613311369062730283981514934442191850153289414950011343981707162831339010347548348151780275353533067024262382500013859480447982257858634909837193070301296334771453553006991211751394009879561489988903020178389437318801443130068)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [379774012408507805732023416485003719904185636925229270235806598186310942141033543581324364444891984611874219554736774332440222437,38483182629838483495600679726623174056268954007034418369415926746988835864471484120846304340478036511650241157894,26611551471292030642556638146501383,112498021908509621475820009055347863115289884623480265897679626,334986226591490000060616461312054795019,181237622382752303759157608593258002904407556397836,3288206918668078470170923113229,2582562669392993130873877712745957711189411403801865757624839334677625092138957746635551089326129991081525588808339397426,38483182629838483495600679727351808285150538614751799283907564634960705415603628511594579071862488287751828511642,2700651024622568840187506703956555796487067,2582562669392993130872510614195599210606875106711335425259578322039969661762017707326070306180569740357005721749829032945,1243916967761755824076234712211199002493690521288983071299262541696696303202902197606670398711505388053163812080421397124109676665014535346822136,754363215154614640961236850937333438151757645295655935]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1155375449866436211277738753186888859944445783123813203239830396639019836243224384288567130868491544592321766616124529776088698262003773494747504835970648701872132276811569055205595128406434732024324331974806026318954635878506715598939586016699849121156038406679278589903210610373901146102604188065082359690586391212445333001162990795095325688627454110605982465806191154322179832110657546869501704893152037250612006640387818595550390153135921368824891292411118922247886390580746566932695736109325458429232602248144918968305845397746635941134849362587095255719772906572869331564378931684171652197138438222642247343158415710646300600998783957716228303029235868533616712317392654863774646847293256282460028875301677123139922018647181762376034360526234449173926522989997403154530014842694034822584700447597801374660099381992545359200480528517404772539264891181441989448503095120682817299749654428585435925974202580031261837313144224933321278704945853044899455299597437498399940163325705055525035096039302710091410773604467518755682760221818080360810219819906098839835430351042147388925635119343351437553517166312998619308745630681639051673570727647422827038427710252139750769380000996252017687322840656446311707127669990769854912491883227858060001660776765967250122827385460014554221782127240577572015343199825341698965729501834387866577034965920714490614836252456347286711763400804388519494644747398065946401602432904181468271945084972281629529403032336210021824904096170638345579961161180111013227947660727364616497779692547230247640730473470793223367788927563562575513577463741660778813471241452647128889258320870360773215839812832764367249192347947454264555144512867519839732494395248653503352961338161384597806089120182139776226262466484246823355290675554975345762276114551205459823706401110916742569458944042498405180114907355896489637653153911660051464569901516565152983443780654866266152639835420604789131282324968334605833313678916363691279453431474577294178597550525399878795787949465139394827960552721303385964333495572640557348041371155998958933833448576480700804875421956498155590189604581599968688215135446334162314213462558892796107202298047916989355195575312660296243924306983193362354288149844994812514372228634055389115429350189138759286411452331901575285689478133679896108689292297058849927285318977397222012156524763168039112923960831533382322578093538898703119535108342150661180060375617966604736284973132549424272284151974124725319224777322644883251281449666771544588290442512215184783192233687138542428234733258662649113696314643590835083781117953928378053058946411550237579736754883888872493719509579010534456779044736731256768223487367907447760811668477504892102191490227795158583852923079451403903412621967456094302747170692924407650686863920)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [180786690857339584946068480707029900775,1383005125890874026729080467310815207747940216016903658,4697654129618955504834067349441305426790455073477527738551447617906024898958613423959743486529295412155751915,2700651024622568861949056900735418999676396,26936258217225494326579274665303534,4045167602329156924482310003208702486799887588446247984255345501419092566089017039312979351507816142979916698827712732656,271182714648602610782129703237834251761,190366609926386249553681700192157647934249507069426,26611551472499923282298785941790196,14012081260928117072784669495847640604270717515105732523649486120585326593562299825654236230773446471868202325976263687524003439223321294159283854837,2800597457848052635334684084424293212305543322518041599900683196395719375788649665074370478407973849990462355291956989591670145261051,42269215107799165185404467014704636,341192885554176148447223646762113519896993208858103142564062973237347418625924343783799755490511821217548429738455043744624385533,334986226631124635123293915403310079487]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 44167792718432212273958785086815400285166080652582219927047576042551484561567153866054568267835891384517260388226066361861184829980979490801936318957930830031330061323400568215413663969943759575473180182991479983870911103835956891825666281353641226754943045125807794691215251560816983989648784887528283493901988784581595076505938464752980655608509237408337915194005636077729486101859285178696771622188892154256226488272197470642272204961688054512126347715716182447827959520185406496706717263382168186454694803806430051050749990123532101862613277684753978846651619818703401260946986259708272379548934986280910804515605271760221261109442049458706206965008304866571119859148118073955225548677963814841106447438508932005027440553981704754232422061480364237080011672310910235943233346036009227604482086396972814186408202220351975915256873124135428150250935918166736051601025023158905162725319506291004759794235774097303630352478791797813649694812356577300783765472798839280170283110964569962392949895725605450404961374770280495812151689003765594253308218481811218325108410892077180534796135605698728083278411625928741946678229729899880593767858721793633740468270678110324709822814734783740498796305489390607620964882398630930279654944935086830025225721778530109270021423030250489492091358862216283877485215198710862286962124208976050486705919617684886528873756357918970774688030806992807919550169903829603949985297964069077461508260163802148570710015419439778802152336213016061498827458110064839144061913070536384268133417266484793205252959807287104532808502573750663294245759338385976102090916492188135133799078538260849855359920477427258288379379431035567825454525991749064872753590227090245401031005618675589238955557447069865732574292690377163288379898854946677781686792818745677982499472261386236946238910980609000170612710763998416290311539348318892820084598786516887518630971587602593223453834049070088609455703169467591709833183853158302048783660259173121296956388778770326296888410809335209006064783081837112315905558909847882459224303365953611979958884624214968338757280063317678329158292697761247966450943256979077487354051769822666530428231571094877740942971445344332008499291731368411755786484702599941551304490520699943769163683589110160420669580174792031392190148216704322133519640154058111441262055142317234306665129281427275179536158420225130332828318861407412220999460363883975085075727286512611115132988094763589675991350664440376995585088728099119291282845275496862116480884711267609383480700270131784080850850334232975439104806887110390984776666549758227145345186969863928541918774868890283470489126779161446555554278184348065349898422534932736617549226045917216431917939267465494480538273816849575610565543271347260773858942750202170319741144409870898190642200)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4700816985437161072016929439271768190297369265961411914904182473714937860295859662063660538499979205306032380988304236034,38509092744701223410222741326911456402838938165841666878928037823424690851127731768201001791434637344447362944319970621890051,11689247307139819411862226097402292263350765280803499565676104059337321565883072885092859451634427289129402536362621597739443952017202288211762716164,2967429077461865220762482914508515754778118,13612473057827120723480549302510021343090250404667106255936293456035290188713002761310418046412648490060398305720238713506262015395653372038271311368,1539629476922548054900871334206334023426028494378972798346719831807577983631775200801082544387669913941798365358600730522673341061473124065844746,197402040834368852134831613200346357282,121319355060043456867103957465123348651404796468771,1617117518271701265263543269279058100330025,2177973983284185192088931905767614252424747,204715715834702797636837746147764379192,13247426716993504584752899851670696856081505854,187944913917470696969516908704594411480735833276971391273045282225209325615986961299594892689817359386308571333721116410560863127219143286384,329669314529127008725411999445253889789,59663484869456916142308905537143288498936034193200148430036797,610775741839181922157536204023232861582546587832485969809460464435075095539053627772209649074012406283801132171108240,40988466193584769485346605476731421368984105454694945367588082726429241833899951934560436876181401716666526257718915869286388,13247867771463372782563170262582384840262393853,1484713583129695475736634249271431663111337350682353663]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2417452701578938625511407068900251324898578124754832703982841087768799046878274040749077203266431497617348846759045146937177599672454868247056079074885138788465886970394774235094573346549366413124309038460916750458882760867028805374479166054911522745480631207006984252902687733221517600000948967746910570074096481254956273676818763647869575573734564342717876932449819315353250573096238059423494077332396452591473260984941332658298066546111003392698916315785579821035117977430615965525767201082166808023521571521367218403759002981027318295509097887499615667474589197836622097363836858425180818244376522777006969105526714130189348624938345713085878243297098062684979538931343057426254576762339140506288325676655352329161380033218536300567277982263471226515952873981422867776594649546514950346679476693700701441068290644799192173093782160306884317862262784608569276872679312697027661942486625622425961378398910610451981506955041389035136509029714902351026872416494870008437499517821800148137466189054785568485928222769778568132999278491896842965681435478856956781829659749429344776297751763725677104942462802559624962010411035951898259899317591333867907839719328709303701518242410725335012183484301028884982416746613416507027947504569523578686427549464439886701619168465990944583304714346653448446775379549276913609644639208301036575848156555888971855350688583714183274692521591078695362778569682667937638937660396772829582260249735911024371207887460639752989840346638062559314928214592899449128893032757481038400038654030084014608556933352808338155633519635124247583868079449066465737933123968205256336864862588831820668954068400141902493614891013994594502216073101138117644737760884933371194291555544278997517625651013257706181404105078230627077527515143973757517576223931282063480313212216395344366291375637463152191629130427182182645411916845799811292846507937182259265279316680945003236767767207150192964885403916620510235527480781642625814694312745945684607188460201465273558004168581045538626258393671014326213401350696220834612464892201351195842161919758296868813390062743170098093166225090248276099254271438000268421697601957647248084344146635399391828522679538514879517539065684115687571266824340874917844397665150233261451054925737110455428594629033614092969448588088907255168315690277856929505455569546055657162093185854546812015445682172933812052733192220970774822256489893780972151404403576427778083854685900218251693004293075218909982103286964796723238813725190987467662743956861573864531611188351762629820748266059429646434381417250967939347165492782071931371584644870305050962936662149644975303847537599999168935900162796812323916386125524570647312206231369784936885006167038844451805205173694718896176262914851265326000809254233452846833522608214592740118529983538181826056335596314192315345612331021572229059911776096326)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [359057019281897600602710134,11419359164859204777793346911067241033534152825,61751107032256616536345445503092119875784481714568251841093160970091409460317946448511338717175988207640091072287983445120745568490393513769632884256871787901591675,13711625157290477492360876517648491015272161843624572945349465317518347882210459108846669465846669857459353737935758523465049476188787510830958747798,74557585673728261982121118655179792673650706522520259986506404349984752873419632296362789449040607990520559542586,44645795067494367211082471006847603810629140271546456261916669266408080846863294882844215824468225841693343195499,36997502145960387247928571922227564,36997581385003233888797828038533485,303088081007837899793567166108914688366,2996128589356350309934592839757692853205308452248516392677243899284562922307399125662029740033866137300977419371069678041,201066786029627160485758439778672769333988795931148674832430989279009085157944847410022768021967224091302498051626270017621959156,44175180568151478657160417617455739610209970223134569310307739937288593919]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1581025116980242732562576159916015654968656853767990212012523573259214728444344482364003404117264526319358133802125944737069718538095927538226825360683974530897941443009012117065005073352956928233971731282867881238261652907138493069573234590660027789932181183477611397228878400341204193110467822762039802354270063997094663494876099588915593855341885708177032623862926948693840272005980985379926737035540904072970544780206629002506592727631401193369048583691474538575849392076542098610831102005937189605802235792175964861484534577899159426014458354483026419292902616575969221671882135247036845304212284253000779119426631627833563404522356996425645979161216983035099672391487649847548656395282025089152315836885103561480203976640455356844413475360301187177057415003679698345293568997517639796835131364134040091539487478565538624840679422069260560444128519668585273432814356355339584330079193791561116894612224821543251158973968048882433809641899138457865801460060098624695516623918867391859905018394446437459282144139375293004817600777885903211740426435793520420055235303674096429729156656066852336194302247428649711366042403321697792183687239976075016347391679864438014199175103614154208131395217667326824448109522494196466841877195373225155879608100430408935569499875308606011161242933751701303890433341089850254949802866365312177696529957439821936235064162437016433001728690518277477111593764558168230851998874780591686715236734018249414904747833312469517430394500498684536634607399229785331780852945948825770828886897339407001516096021123574588269937822099103263473952705039982104520763570151691648555809284165047664603333879028598927922788738744652032700127732281300196142779152948876313681706514549523752908987697106988369545365006493392780468799272633585175227174259084023199041685528714331017863580451953732029883823693793581126032920838968377490026020226604112249326363635012761692699266924082571480011242038282084377472036743884212887163370340351054028775381028033603221710620822020520933136753982713462683003984658487791342547997232470780843561695525550698349209410273768825637301845069506065017110351409266600505339924227116399598184758314434820487063093102945576682939884508640080628982858214193830284989615797705785901112493020704217967551046421333881327809086819976337951382666988372532438949840657366854770616046741094249849234396981233748897747275180750511011214335029625170430205361964140887496429875428312472834719179074361320412480313275508058137483556611128877925788732514497854832893461038677514940018479916323558220315663459325973801555187441935802103542913791789063933340300311453162050685217709679944308398915650965023506114818677794758416729893486006381776986716001157401825020717255142704630903904072974014589238902757138452313144706188943469706654458186072)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [766340221295554318121793101273396295880183535110857369,3308045391662868248526655529626,13512257003047298836154175039096944432964397214487589071715401789303097957101457687843411383789595588138584838233174260464814689902972469887027487387,1515240816373204363561281801584789844545254825909793027335119222302253830579781331405705930198312351238599142044755039164014907160505846415336093,766340221518589000672551178952170961131822934826689183,2221506864030051546098453189045745735180960,204715715834671364975213941032008065697,114783248565251158397512205646085958383337141734932057968347658296402616762223357220963151385795672701581204796348900384937553380138241349499862823051941,3288098111949878052395382514344,208782971285150619875809524956892295673687604372748521467330866662148786638741219083460367814128066481816550293233392209091114448392143610537,315254232085266466592862688359668025569992708105361905469493143414445394626824472608706813944023330803968059423957674,315254232085266466592862688359668025569992708105361905469493020748948322677765677638921168429366224933119502823039659,315254232085266466592862688359668025569992708105361905469493143414445394626824472608706813946442510662827017213420204,315254232085266466592862688359668025569992708105361905469493143414445394626824472608706813946441182443197317773370029,2582562669242502894328731143042400465469380264799124729606087830851136672782946079610526219849257047349878925013607883438,2582562669242502894328731143042400465469380264799124729606086825975384659376568657988363504646747993162018201426301395631,2582562669242502894328731143042400465469380264799124729606086825975384659376568685211617634618614483268032333018554278576,315254232085266466592862688359668025569992708105361905469493020748948322677792902222441385450454325472563646649442993,13720500699921726237041600761153439498222194747766353231758858156444714595235189509842031226383185328768730454387795915992494161866629810,2582562669242502894328731143042400465469380264799124729606087830851136672782946117724145643835203504854579840935763485363,315254232085266466592862688359668025569992708105361905469493143414445394626824475932020231941684342706349898578633396,2582562669242502894328731143042400465469380264799124729606087830851136672782946117724145643835203504854579840935763485365,2582562669242502894328731143042400465469380264799124729606087830851136672782946117724145643835203503526360211236323435190,204451392589833233312392246144316188964578431066369313474876555151413598585653148738176063211055514842529474237027418288244761271,2582562669242502894328731143042400465469380264799124729606086825975408607907818011102317003604431065412071053585394279096,315254232085266466592862688359668025569992708105361905469493143414445394626824475932020231941682719338815019785757369,2582562669242502894328731143042400465469380264799124729606087830851136672782946117727468794974116086213235360238936367802,2582562669242502894328731143042400465469380264799124729606086825975384659376568657987033952082880936515765922192085328571,315254232085266466592862688359668025569992708105361905469493143414445394626824472608706813944023330803968059423957692,26444821314279186460970941052453883993601656698836047896115557898807082786125236779125292563232446597407912765031511390003901,315254232085266466592862688359668025569992708105361905469493143414445394626824472608706813946442510662827017213420222,2582562669242502894328731143042400465469380264799124729606086825975384659376479455007569382154170969513721129958327296703,315254232085266466592862688359668025569992708105361905469493020748951246082497314478754632409252089190582771301589696,2582562669242502894328731143042400465469380264799124729606086825975384659376568685211617472319706647393232221475948307137,2582562669242502894328731143042400465469380264799124729606087830851136675706350811244042739895239272202234006445347676866,26444821314279186460970941052453883993601656698836047896115557898807082786125237046739679463308360409460405234619379664134851,2582562669242502894328731143042400465469380264799124729606087830851136675706350811247366053313236931590768853405709476548,1674865808095913847295117280414238219997826507295697415986188739800380198608794842451924229422717746889364810177726877662957591962309,204451392589833233312392246144316188964578431066369313474876555151412393259460448119133224287288873867804788942797844421969814214,315254232085266466592862688359668025569992708105361905469493118894516740772602738875154379539076392904142104486322887,2955839206779730312420344633486098224862312643686975157580529404589562888078338640514882056974305872779278944026489989597190823191240,2582562669242502894328731143042400465469380264799124729606086825975384659376568657988363504646747993162018201426301395657,315254232085266466592862688359668025569992708105361905469493143414445394805279440174943825890081000819182676071260874,315254232085266466592862688359668025569992708105361905469493143414445394626824472608706813944023330803968059423957707,11630828274862150773614994679779845051530623603132891528304082876260761966206474414732174544236404172662654594223477880531551630322148048,11630828276216158712129116659073458580732475525972933161287328610398417074368220846346110900580676552038984526078056960944798343085794062,112124517759918034133889126917415815344871193202757079246857389738742232396427275147697799500400720433034366522781964069243615698790889967081485599089427,11062503686205093290140650945922930095686755092,170161711487531678120747427659879293719,2582562669242502894328731143042400465469380264799124729606087830949282241201040916676414994474149332779288601635913311000,5527943899511873966198794840257308453664608773660133253643055170576494042893812376402526292921957892833946375682191893273,38483182627596004222761582512691371550093069618105836324085697086910229725243680245496864652746960938082307777306,4697654129345215399965540406018479736111597903015449598696430687030009342817023482392617872933721527734608667,329669314529127012710233048909237199644,5003424393025470658927943962034388569252205141970289485268376244149015918897694481396494596348947484149617287375035147037,55661182876504630746547945219925800764781910224428830398926027001751675679,1419778842146177923113887248965607416387349187417607772556432880001448820849447520583231686614883066664051794730451893831219720332066,220665883797433188340466011341791077155,38944762041267400859779970424939301,11630828274861489546148971108007855059357309335415101485912385639583028088088619914272532448759240499471050953565519423886996348382323495,1400961865891750084465633453931906459156453945992717098,291120647708510662520543302435427001131,334986226591504509679947660816010715948,11330123517623202208156931598945993977303737175,38944762046103104120243892710253400,315254232085266466592862688359668025666335345184894955750412632819027218241189064460763517314445381426328556135359321,315254232085266466592862688362652086568307833122403682956441491764398628210267628283243551222563959631745874678358894,315254232085266466592862729109339492094946998197182038121766562874971975338560813615338106032907868862630398852703177,329669314529127011234169193469752910794,1419778842146177923113887248965607416821237851868883748801363342595910227565887464434673753541694768455005857730043764527469439329247,360820215671353797902874100767345974714644239332499381406246775729728219644629132960538566078376803708748653939272309678536762345,2167572404936985090752917038906207366592737071841755868309437675095669328359658119193573008363,13533772358040950107990332379285255034758665227513313972841648790506638789034660381361012871747562602519210143490720848645488522834937200413952316736657513388892598641887413640048427277109388879839169242080083662638082665278047280617858047]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 50271257780565591177336017157617157589128703860172644918709232861878838770347702167807953861078296920439107139071026464753170075421140559127830994858525516143184341668010849370556423520671413274617169985289545771140273707925435524916079930770443804646155711752421593746612198161439463385796243812814780764823323999588263428542692709722624556784712416711945574715952143759443375752227904473600965931552240758353299023639900601351760704940632930324763191492263375528720497878645438909343467828197366736185062869893989758716338153823133516060364252848885682434406776780140084610137786881711975071952069518584621341553634187835575114456166975415446684760188404613140007448372876598892518083695882590410161826784326045987378278468337820730981946803936437402432522081292733967365371139722381856980242342559172835972782533365624145052281919713129286080309460340564502259539713804487627380848804204329267163959670873809484611020927060697762813869960363399383755289101890977030494334957167404104169135049043815100324314727844600357147628403086385626474771181363587786113077345177243650860839053502492184248212278430159441845579210776837975238068762311982202767986399482496841208212502954368326593404652770987469830263366254908403288471447883936080517397489984554704945658207491572000869388112386264301319910875015702974413413546155851048328642525259673500840649584890319403040851315991767528236749652727741614271944191760238401552776326783533550267314004478521416279803749087450438047192031194906159374554957669076774048277135586599406562997206246582244724842224292398808241618816565440437200769654508436099653736642872717473718344338387941281754646512573900372896881742409454836560444263779619653500106365303215500613955672611195471301783458569663876426164699497458699217854889148232979369186348154512014520272343443747058089740338732884599566893496738200346925915822660718563069916356213082114326930237065618360647130404496980670525529131491907784661025841145590801265694099844585504510537513426460736555877710558360918741584381867189100418782286166531417162860093242232164188420387625311037221356700578651915640970332015266258231869178496280714774886940650927571045936602402439549724687259723654871525837072389094204689567163708114859695084826053393841249586159381618439893907219655123200626053896341629287670151427235077811211416235761461983601508781982836800623578923997448275993368141394300565263888973801136387706102671983621418545778587026275422634439249235159644611483846919530721451275466906042597512761692981661037143112149953544546697005770122534507717845483951035499749645410127910770837521668405225397333485557433317672305730464956091475030603095639943631344536609434970586310231692967781954468238968702049366895524835526366894838512707834804418132883504058483360028969083036183359368896923910583251645480854415870534646963417164301438711498974741128620805892459571522735507747223530613558069093690731357320976674999997928331590648797825790231494933340963095151082179658709128567320681958035748932694324616388376041303151351352882152791365296209431730594023593526697328)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [38483182627596004222761558637654788289347576316515497528126542092166408438590042200115083802281814766692327335205,40891873363220765035453339414570278,101247788698510399139044794251192142749042329349397871990678824,21696115886713367581569410883856090192613504910596813965337901,980516218044207988565208048942,198363011333648799492894418841748411662929912346608859274247730158672542548235634897237019646011000186696400440877479221064158548753431766321,5084119701715686570273469592603710004559728395289196220360671688395867220112169309018306515650534809421921819676737905970,22478485501537694867259449204257257754632017839933316115155566419617850373006782954281828455413710542590924763133172250682675,506643178420609789378596670627011254870746479997748722627869940781504414623028,315254232085284389472648458348809313286703570148670251253780927237276889021866197123302879512079646676553422946280757,40891873363220617479515155763832118,4842033775645038872071441310356996169846439952947836505797363842438985194048390427473263907303589118305141348444485559607,2582562669242502894328731143042400465469380264799124729606087830851136672782946117724145481536295667651560099693717464377,1419778842146177923113887854536597825646199272552648325213261475539257436343873041020667164020493001284814036254468611613732047529274,493794873331195913633094482813562315283185784162846845106185646462274446940982882212054237795521724889564359461807419,270789681169872260714414851145316643954137654235297711960996733221213017474413036860916903024623096633365046318389163013242463548,184143753228596796352589407881275455525945490144733725615354400109509430329243324544452418664655698703790537498173287552786736445,2743955749699425642976006982941559784500978740226234877338325978957257125611179559848856012623743963456542564838778447166,22478485501537694867259449204257257754632017839933316115155566419617850378994555162426537711456506210065411094781667286558015,22478485501537694867259449204257257754632017839933316115155566419617850378994555162426537711456506210066149018601008020956480,329669314647975300668005695901285229889,184143753228596796352589407881275455525945490144733725615354400109509430329243324544452418664655698703790537498173283154740225346,2218309068143593559772486460582434767925210195151542996318746169848642927995394364025832030284559656678980935878446637562113208460611,2218309068143593559772486460582434767925210195151543011143752095013782073319467038419405732623532380901774400555250440075241087673668,184143753228596796352589407881275455525945490144733725615354400109509430329243324544452418664655698654269308263783455139154732357,184143753228596796352589407881275455525945490144733725615354400109509430255647617429915196939416413300688377526669712119740605766,1508505626448664955720412429363408531668545455265658680240983245697101253257210390446614896700852319067024250655197353356315402020167,2218309068143593559772486460510762115522605928757720733053593436639270836260951858341666337186122117234100895945930361496398347740488,22478485501537694867259449204257257754632017839933316115155566419617850373006782954281828455413710548635996691159274303366473,22478485501537694867259449204257257754632017839933316115155566419617850378994555162426537711294207308274608222689631542551882,1508505626448664955720412429363408531668545455265658680240983245697101253056294083084311990799882884494923965834255682460157030278475,1508505626448664955720412429363408531668545455265658680240983245697101253257161338616685775242628146037569291149531056683005866255692,184143753228596796352589407881275455525945490144733725615354400109509430304723395890598196930922146269385590560273457199802590541,38944762046106646003185838661313871,270789681169872260714414851145316744131492898412654466089121586483743328650118982085826957223425135784396232312811199947643921744,22478485501537694867259449204257257754632017839933316115155566419617850373006782954281828455413710542590924763133172250682705,329669314529125802308349581039601460562,25486202549456862777808779901964391561729443893157778499430029291940010292021382442038918810962168705561897495912192262167149571467224404,335786026153444606074524082705210458632002158062158888037010538401166612467938874172771534747861382893951189038731883510897943893,35537188440980157873470171854349654,4460688102808745235149596245723932246663079255,95279745227665322362052371317100870332265835937877752811344231211665596926755413752077512712978103340188379995224918620850169298235238229336,25486202549456862777808779901964391561729443893157778499430031101191404625086935935335559571710728912905407896546005378691899695109875033,2967430407258006159068145383198879702984026,124307594242435010602376027357933224453438930532786423128525610116231514183473609408683874338579497323044472620161498718614574256860558370139,41657524977319447509379147341180510025884494832988,1676260544721728074391595157166590254883226663133914461,1484780446829603364548063131017383164029153170867791198,93547390251300693359457009509170190749223076111712,21696213849686153918137350046019997587559733114065427449881953,1508709613137665802145415503259554146459460898710496611,1609775159568072250615282525131880032309431178113405192271187604670984573368345790617721818796378847886552722854026679226994621002172975070422372,315254232085266466592862835049136404873778916162961902364072315219521680117158040694453963007433995720538919819912549,5516497791230301218431796684134,309374195956221490938040243846760941782969902931066690344155509007086158907707292980411019611270001001980668376620050628250543463,195846304571209691234776208689040940844425784272232,7428555855918870399479455059054123931205243901946857196098602786827813819011155852435490364672572690821810327366108133181980753243681301370865124686871549551979,270789681169872260714414851145043237613539777744706684115714203964968443290659728769373745921038491331557066057464810162511521133,43567289322432872092537091097011566,2582562669242502894328731143042400465469380264799124729606087830851136675706350811247366053313236931590768853405709477231,2582562669242502894328731143042400465469380264799124729606087830851136675706350811248695281309021847463672660463305467248,1677031144036894335155397195410640965608818,315254232085284389472648458348811255955595795877741170715687750756183531428705249262824131324489385580838628154778995,334986226591503298244632217834930054516,2814864261346811340001456716493312160277877,343611360027686931152521571837562430838,22478485501537694867259449204257257754632017839933316115155566419617850378994555162426537711294207302229536294650333471286669,178646238980455655641566112566593204534055136507242045616900145180443109070978163495937207661973887342823075509748010457599488088658946401702,24214595230353877046236308447288634397888155928753646144655134858040617291678159416837594623992727989414079297127365435683088413552125351,48253156474634975049120713205215994159674183854953258586428933401077306772300070555146724121071182983521481369086,39665940690084158586824515611412777778177395184880964534812477612515371275270151178851361265155806959112977494670962463974911]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 44933078047616586612057357750827793491393737783793954751680042208243102872852720783771745217901725830132337422004584767635858154911600875762401815766023213751218488357709772314435377741203885954883687341383734169827206353433631146000517833816532342479296885546607977410833959123386139961953813624696095573390918434987216210871252811366299856569929347222238642158165430220436574567164138253702734124702086927009369177167685862288660525684102005139372072582130667290090618090951321153078228640219406047675066108392717049022180397566187385003069876537917579181104114680725296982126598848413069655466477378313307087580555936108673963275770018879286660985633030617916979087091119892632836275017355915851269911480772151146523044199269203515786675351504716452883813879618167097180884051421836785161979251801792167330481690347873798778003645957017799367700575644510778845736175558734933991312574792528894941532112387455766807040386423204805442830992229594823771161191700082051152089230022312824694061907234236230788290647398022098987273920992880266534742365086514104621830580554963100896313223270572972350944869433368184443348432068939144277463898971370667570741643034803783730188203483939053792860440785867283209829193517889979608014240456968888087654428115017992483426920735326750822095496032450288489141126501476951705419151665781803598782011438670376659954650255452649941832320821991957330366949769438343447653735619011428569236451560529556840003701463144764750606277142719581091024078397833147327028413376675397513883615724037425440937821151382360314632786058492302654620605583254927353233644641742494152305270309951105581411967645975974577694088031130589814130010015423533182917214921593653140412448540690140779262725642950391977722970761766428952489580924877789123583976276304542724912350470014902140388932746414066282456517367882746213107967437530710028640419575791622065833339995894836189272861851013751571402722106418869993454413379579850821763507122413412407348127636328044131279486619334542966181685633515660585082694049592124735926735390590718275428696714991238397310542799282756004613956394144526614506070694678191587032128868612528802831591347940097071890698859449482238354330939539217352775466461020480175080360016456612644114453045699276688608444882849070024437004202403119241760362498862685739396789817084901495725598387388756351654095642379659556972453201689466443195122643896300867951908818603007202518251377003710500358291162684060655648355102313099981590623851246779425910298972136697710004233798677456499224977202403327808849895184643307686559446622472137267111566593548105554975290165467931573401801576984822436171722787920182935051758220147977415081045157940734264686869791713076217458174897644551848263230983040351850555977919131970534628499936910164183400434839510791918836812239622615962575768967247374683253488500238059892280905621835739804420337633831288143345501529771215759257403894664814308446888370811666488135986878013071666299779419128053002534239973021748770574187060370227076872)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [14011188025491078168761398300236706942934189954851269932061296695923004584055498487208727879403969137094291213609766907162659490809678879005826196992,1674865808095913847295117280414238219997826507295697415986188739800370326385459411694511863181513072182538945063292700414519520896514,11419359164859772804110540509866814670997300750,93547390278531258811273556319309683087225040414227,26936109630568790988305232090539540,610769579226742023794714765272050796264547075377486536168492935103048826476983211430629544445953482984782662161507861,303082807254484881892779219302358296086,26936109645076196025618161952007703,1673873170341459042344083068000384366364293046824254496279203150017729396343906274678386903644215584334950688728231564581235491146963466259113500,43893620448823244052956347889722909,5003424393025470658926303357108657530587468667470890050496246405141067619127650201415320470803607166684154122056237164062,40323965894318518569900167128688171,336451048437870073551110694863783343698733667537943772209751611464185648280768796840680614385039633100230341565580633225507743277,37159860451947081091712515110774318,5890277889970089727675868310976077329672630452474320749917366723471869373710856134277887876707425606634153840,11630828276216158712124190205845106893089585786433710638766506656855509268900335159706157240459684658874527941120544168078870028537145233,95279745238762772169721358778105569773615521658591575602522892878656135150228610849594750079347512996276736337548249295947957119959437518774,549772505721537258403235345211766619467288937855133862478093486838103102700600198890173783486021323788995367344398633661830407251025988923145393957813463007,421299992196020200652994143659358252424490042336193078415951800299,18255515857436882412327970889022438408363349181042964366034192837360811090439242552290112982027442959004134398268536910715748981906949101156089875055554668106791202238664878467085630547967]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 148363849628774808319305295852323352344374505373503049063713842824286529392771504504970722409117202004478765498128603450890482666009898671243366599255725542902454447681076047437850682617814320646762281629057553695710161467335389919752425452217167809825978049082899226443793692624308142236245811047582900447163637010605231444984040243877711429624230340366005636042818861311040674864402511475651128464891760197763764375154450871248023440721488148979531152209259747948085670475145101518012673074074318048666319847091553790621772891285019904681592363236218865394347775974221137641429242901580289421150040112286407505560071718035364471676329458603392123553443345447418897873155966728114060429081947860718167815332937301125081224263045247142265625889162010267405221871718321765014137434898278783063222025044813736842095042504018682963078913700726108443898839597182249103109959113094333778775564220894574842627197735806018382726857070683559176178121418634207936089557944756717756747766531680066131037059966165631481262378210597082592539878334162947234146964365449125360948106016094021165064545864198093942913442549377839774888552717888899521931705643535686806409545483049356336646984393370026975078657241136892753041841285114754333308751816559665473018447920392646753815556425066499138591713246242758236709174978077694425039761911549858973351980860074362512040199499831370839081431939746559853155568380051703475150877447410162927012085433615565544749935039346452525916955824935733398084824772803011056617027635173440000554351544696253812249573626027684649321189032475756925173024390336855502629522703926751776853015764690128180279063799540530510317776478811840256406330255778378412780947610794892844796483616656937087839937308965804402059909240145120863520055367080210746488586269058318974988598933694948457836049110991464142971532070150791610853047913176025383328976915111495179560752490160840385001049888319996193709711749226106744687958552715088535389926228817901484236778568806134544946056037928889439196075577517848041482460863793508045851938077640755935182427283879000138008507682944114661616242404299038367780291239865237814324457801006311143176419526928873433900333363177002602736440530314195971716582714033404464459308315105976488445759397013272662685949438984063524183470326698693676527914095581656742733186141091457640020554719541607433074909155631800154213263864955866007189251056145023456714139562280913128004274408118267252647568525283724006762470896090288427323919249262578110822544400542349648663645956474007199746957563899554244442231234128458208630951377304322366574648539245620188678168071077617568211471230934034690855643435927672078312711798729283786633099554585478692178558826844058035977214174173457349327481912704038694183738517416452069216443312367969021244322042503223526140168877106027648590209015838125109314362222611094)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [173312846961858253361645194975213809171741127469239893682181297033806688434386402676244738316578738408864700676740726535605037079,2800569703908964683979995851052686924071673333116001157010096623236186135708137169716169928791149311739026127942361180161928197154844,27188509279168216134791845773990751413408611967170864267810787792485913549252680665746117896967909703840456626862106580461606,397742645509565734193309738,114787070478712182210907439992290836152557616386972959252329585458705585086940260121797526589144778142356646692991567284937808973769647069451467050035245,40242836246231176733278310504081486,329669314608361218967845431165408782425,2700651025271695108202441393321888502425691,289791906777763158809924283651164088630,49455610277015177661800127269072166042694538131710695357125201176106044930298012975057871373898155964841332943163,187943051382146979358016520288859537374754033195331745433014673575472705848640132786865098006154241710768016283634668977877465025157053655357,224759031951069670272195084406808908212996208421129991987548414703359520914493568323669960964721616336167759778451699538185005374,49455610277015177661800127269072166042694538131710695357125201176106044930298013299606140430299175906418719041920,405140359389308337593184622709364614072126211558751338478288012648449204023634350165412573190887825236687961509177806,43567457720965612307584063237171664,27188509279168216281607114172294204013649087371590979723559116847613398791494047079744084706465890000203199861314947683297781,3318909824117213883641582736082855397144605953023787142066746556699964568432991230691225369641811901530656221220246235647]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 956224573966335302630252461539940552970393302811201876096421928555346576810409868487989514645301156849679108546428471967155366554207731908985309950606455814231519747132649775182482284573370924785242783457539590151706656195148761220858437762916249375794952049409606384221865654325321611592527044361282341956952676490701402308876637765180814422054156236273140872752482351587623053207736535865398228046572516835955659299604171007455433340810640479488275942918404336948259302354695323426920312055411871746833197110967889113728249492865676509902437252539987132021499123625039837488917484104621446487197927893850685715052923012940722180287007683449959785151862034784211440792143071106737129402140439638893038493534574005032415194038498338350425337842996571464040952112390105561412271286818788915059433756020388803961128045997022729467989938418904559640481299602762939278376362665070331134937792480464602347268624750020541963136080561451602579242372537014422588493617714615055261432874060179468763142602003512947419374765966844871526694722466204807355559312926497754168277257674770401755486745680869285506800830325839919122501452247436855464863885362766273677629813096701205379855700346255630280314542436315538996315584487086654500039149942635994475612644089593522632353185615266209585951852866127596118653057778730478071832823503858347721908218392844177500488553240845905104070769226714947093398667783935176638489636158659311121693568444114052963833120020244201255994678763199391298296831447674877170146721851540083596778131026910669064198451334234994292403737295317950112486110389786223586234211826585439761023804183924193144616817178505847170216668198338192167520007211870292894572008867175351036731616694428408027593984159178452720888322387985309287190743969829801158258811911401314577959338352681422077739600355398275082128605017197953028514405589099802859092765435995023894751333662802013728722022792698614152222936938959383922519259347847635556742107275543463182511796548202568218458372430513809784268386581363858944530393341124579077622303080936254813777138029245296912500701029054378178360040940810923646495239142243533455607196493514276116520539738904049714627227597696333868922129946201643210469996398715860313622263681279981692893261741723737979402472732343647665036739005619794771062573509021010606120802597962122636754192286795334326405688127287716738284443921000394005849352710247565113183488923622023269036444294283792327524259087192952241710008056210404887107527748432470430716463854349780712610477101540836352579257978337212630985027833842916780668812592049871231513414347237858868476321067209032563926765288770948394753390603840334799450154222658281827221897949867349922812401378603575633060242734323591266807687449690094216037149869173118073159404810087023711118106702350563142146253227295551092798783404825064735046075501220760443584885053464045)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6037061801393454304418960848275410893883610611781090741836572409192632437780519161994369064106473650573650610,38483182627596004222761558637654788277587000501142810726256472259393105817409081709509103469449799648098081942196,27098388713229707026021020586584758,402582038136814802204469945,38483182627596004222761566596405137544694791574954433718995294965670997371064582629397791661904152251809082223293,270789681169872260714414851145316744131495385150334834798760712262897518917642250797362953057288648338335125625069851035023026928,4697654129345215359223823075885594272166381897112159512482479523851708379835506004110930992267448122161081310,2667481558591165567024189558413622803578648893264547276894860760321015817100699571365911053724053855449130228924798302388427558071268,11630828274862150743337015242532753973923616004546535262472903270626302295208414263493710718148694178836519269863967741979836179718188010,1419778842146177926808277241001677869243451902382849588942366636551692124578270968426490617656415774344535450984076450798856273243115,271179956003212031039557772901016677356,4150444464392494674166248771330776535268694532036752942955027907904143036603870193,329669314529125802308349574435015502834,315254232085284389472715264981686496734935213755250603976366295213413102678140452112202554997036395054586637559376883,315254232085275429399653887171225950690881116242840290973719266094589198458211968449374993070026291451694442614991860,173312846941672109755113189570996999070721336354688448798171721812646145126875881293276901991346944650068816379974814700832664565,38483182627596004222761582513055621967385393818903235431615106881905681007565956405731579479573005491558284372982,38483182627596004222761582510262916863711529267672395203867649557189579427964208227994522736007306478531045862391,38483182627597098315379288260036589131665701325390533554776203960706104680618686137073307555495460480453313670136,41979636580850028591416277010648479823737140709278080310598160248159089234444073445980006528466874894772246546192821181852665,38483182627596004222761566596769387961987115775751832826524704760666448653386858789632506488730196805285058817018,38483182627596004222761566595919351750538980295440454505600766342592753912837250133147262154903402077463028804603,4697654129345215359223825868605521145134172572932485206577066905958407312383173332636378732628408861339003900,4697654129345215359223823925936628919405101653470578383058160263551568260243652080823968993724123656130505725,38483182627596551502698092504991410308119084782197266986418491819289440971474185407493457026167068799128523877374,38483182627596004489768112134424996958029020423460417950057219545244137346287432185910557890251211356181572463615]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 61494162221728598842396402775996495162982876870805775132912762611553475262232546568789635101503862601404968479309829701011079855943068314920451129588236987670657186444242264556982141137091545710917206033268411942418208375334080247875152010198062947216059984926546076190858943114612425012278973853090554766780426604503906845825330355228683812075756464870226071754036883182066851018483697318229087055476668378960751309033329554736243919667838596936715336665306402210815413060164273635984774453501024227670588152115572043508358395300513727981755105806227756129354609930268833858733787933401960699081271487638535194209132856076010188289328293514641887007666500098500985324882925617993313745307999874878323757611057743553854472157048591791866755559301013052423009211742267727985280464078675805372798616876481879052725108834090074182951053061671527837539409684559701649253932076286444481220304298455253652132701793761564610473957688934897261120806414221717021550069665813417804053623907391894966174878895464813126741225700074872267748483176091554158776854114194964523968610520177399161577878534058084740645348888610980423574593547972855947910803803944304707046799073352198547853778130821812085489724179166208694332040939299128106114646544614748031541905403965412452562257527721715725842739860579975079105523447040442352115542074120442493545751409109571508866587856695601850592784280868123527738501467086924724174763579379090066178179280201533903216067371648899047563486372634070749243288506992185064871154388721699349959136978867493892914683027772654241042217444242436913648743439130426631053683395360988238446172906021087228614374865003574879422896798909000074460794143779532681843129710767376371012921203990082659107579597087925417804501576396064284248408145701025585773872085311733344936315851516609666599751261029352271541561957449165106587515850853964499074081812226114537420894790128566867807708278058977953280899262843335987018907597891636405474335036187201202726914175529214039915875582094139698626890662326651245482879762903549109222229629092287786460884155939412785460547671299798169443149154721810863089878396190038018856403228360079591765160166276754302603849696741100743507553471446499332090916808935532274499633513697933732405644170163043391438709269558912795735810809612855578700280324001472084594829474695543836433794001540926318410213554408784824823037831841336626113168218599244031465079759931884699934708422508102160149412749840441227512712462171901321419331494283540569162448592135062385196604577735518289594752249859475860104156782370620637358050789316351468382786786855841579639789726620147237593409938452589489715241005044907329789199806566937061970970567408433020006153300182415487684435602718920593156230417876152297927975699506159998964863459944387255294899571555339099249281899823268444091712486288934048322847483674686609594945264960710)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4697654129345282165856700745134443270687481208794056221624501481756560192956391521594098916057603394767006720,4697654129345215391817396500680535391037815149377936954490557112366264340272461684975092673880374703001021441,173312846941672109755113189570996999070721336354688448798171721812644538115259862623810249092376710452772074162481674455819070466,173312846941672109755113189570996999070721336354688448798171721812646145053304121614085791054469051615374596365475457248654371843,341189497622158576711108713698177780734036183233982154034869842374247361344790626457636631713937799428119664022615599268172508164,2582562669242502894328731143042400465469380264799124729606086825975384659376568685211617634618614484005956152359288679429,625545331550389953499152523168312031967020435121943094242921853249777451739025628257402010033395767878357829441137670,173312846941672109755113189570996999070721336354688448798171721812646145249475524562324954202051408563853541187706955113374526471,349989474678694364857645920360537053998089191561883426168832309453255063931557716981807454541746304703590707610752174170633776136,362850979607477441598854384593622647348990633073636481571234436414113903005851390526182335820061405285585442231911028629801380873,360143294359312583337547339491920417169853487492214785697044514948669936884947459253682360814100331478849708627456532954187148298,45284916424801271567827862162167736071654131356296673774749122939706882960698780526299777264484769425119665890844810500221963,44375964467714679707541643782842798448947133724242175969211656469620464121396775344947043792653054174540293901304859000417292,43714908498924431108589728474810027409118729041277894749927007674346058330160463999121854582213338889692702689279835642113037,43384380514529306809113770820793641889204526699795754140284683276708855434542308326209259976993481247268907083267323962960910,44045436483319555408065686128826412929032931382760035359569332071983261225778619672034449187433196532116498295292347321265167,42723324545739058210161855512760870849376122016831472921000034481434449643305996980384070766553765962421315871242300604656656,43053852530134182509637813166777256369290324358313613530642358879071652538924152653296665371773623604845111477254812283808785,4697654129345282165856700745134443270687481208794056221624501481756560192956391521594098916057603394767006738,39665940690084158440009247214444512637307875960315449575081923078194373045943754394923141821853599608903492789254720915090451,21156353386434583710340965523803344613125163129234429784933071510332756882595944819470888317285184132370250087312883563211796,173312846941672109755113189570996999070721336354688448798171654393032819960655324998526226015797426561438983814817985034310495253,41979636580850028683156221650251340284689017408507461717540415243785529478073596841944089446723214975009893895304678329134103,5003424393025470658926303357108657033264232257684247895113998258320227518671499404067603030339630273524657109522861632536,41649108596454904383680262902609592373268306505148269062786212070902317021156729779222708222286505660657897610705364173564953,315254232085266466592862688359668025569992708105361905469493020748948322856215202016839989409144461358151366598568986,5366553282131442179345299892007118719366989843431335474506683468405410928784814014494758609979435173490370771784527096859,173312846941672109755113189570996999070721336354688448798171694854347191999772438741880644535431649138732308330665165963122551836,173312846941672109755113189570996999070721336354688448798392685547051456279337509176599522445368803194757760598395683580789500957,199479435614166851676778180210664386627693551060685394962042700639694393813199571212560066363159828308954162246048336493038292589853269928990,341189497622158576711108713698177780734050605789963246493654448858143172913858437183735395958881653000806979061051239474051263519,41979636580850028683156221650251340288169551562541383564226496182598216539186798994960878916485993383608358285285460004678688,4697654129345215359223823925936628919405101653470578383058160263551568260243652080823968993724123656130505761,5003424393025470658926303357108654049142555196021296656299227124197663720455901992332568237159566423422290088434985970722,315254232085266466592862688359668025569992708105361905469493020748948322945418181481734486190371461544937752342146083,41979636580850028591416277010648479823239817472868293668442778000012268394343617295182658811026410917879087049180287806319652,173312846941672109755113189570996999070721336354688448798171721812645542525109284171923573755562316714092870553852146153519426597,44045436483319555408065686128826412929032931382760035359569332071983261249727151233576216519974470800035280877123329964747814,44045436483319555408065686128826412929032931382760035359569332071983261225778619672034449187433196532116498421401934322838567,2582562669242502894328731143042400465469380264799124729606087830851136672782946117724145643835203504264284030577057836072,173312846941672109755113189570996999070721336354688448798171721812646145102355952639333477276819269723097726568984395299871108137,7692768959651509892445045506852862889189303633541909611822350280416350085702706098323893682205304125418435184083020124969876850217011769852024695850,315254232085266466592862688359668025569992708105361905469493020748948322945418178158421068193920998829705421155052587,315254232085266466592862688359668025569992708105361905469493020748948322811613711619778743126073024812854643586608172,11630828274861489546148964343526255955045164543325042872767465003648245002143124719208534175961736198560663019909236106895599491503729709,43714908498924431108589728474810027409118729041277894749927007674346058330160463999121854582213338889692702815389422643686446,2582562669242502894328731143042400465469380264799124729606087830851136672783213732111045719749015556756753618445331967023,1682912857649942229583425204092858366389479422413655887584243993883142310237413791116426328943121097627460456416551345593180371108055667689237552,41649108596454904383680262902609592374760094089168982827151960115789014836560600505973590236527780233923963079466226311867441,5003424393025470676846721951596468622017012505574358205308413417684614863646793791975114403724953284382936486931993832498,5003424393025470658926303357108654049264105396082340929354276192806951950102019406260919027516649776763334275409945668659,4697654129345215391817396500680535391037815149377936954490557112366264340272461684975092673880374703001021492,4842033775645038872071441310356992688583785084441341418121626814693104490855334846039241824055750866188662260710856830005,5003424393025470658926303357108657530587468667470890050496246405141067619127650201415320470803607166684154122056237165622,23669105738717845551435470381602113257306834156568211945688579233012327570941527592443280695568290410930423832115722339274264752116837431,341189497622158576711145429833736301417348772216669735717975786789068553299542121834141071075756562404104129363144217363445034040,21156353386435786421039844042845363241488396321986769043297519041023727488054648176909321344834360474069119523513093232634937,38483182627596004222761558637654788277587000501142810726256472259393105795629016384575364433984469061874495892538,173312846941672109755113189570996999070721336354688448798171654378221671638858416423168529943979476592797614993320855825052445755,4842033775645038872071441310356996169846439952947836505797363842438985194048390427473263907303589118305141348444485561404,199479435614166851676778180210664386627693551060685394962042700639694614642122722245185135545427974972239533093188952153418233755223566953533,173312846941675805797525068179219560410490873003600713698468225373420647409322204358315084646345064936993798991607211792244255806,1419778842146177923113887248965607416387349187417607772554622524233296020017671680010544559976078020822948684854984465987430518991935,173312846941672109755113189570996999070721336354688448798171694852697268068563437501287177731454836526238853131711981940310649920,5124467356060794499067518193658692705078583940966799657585266804239732414071532573057274075753693470313512697061162724417,44293332471615898632672654369338702068968583138871640816801075370814329224223352079669996008939007307355237551139412999515202,11630828274861489546148964343526255955045164543325042872767467718629885516694616622477199278360625723346903612168675652156626186845400131,39665940690084158586824515611412777777680071948471177892657095364368550435169695028054013547715342982219817997658429088443460,4842033775645038872071441310356995672523203543161194350415115695618145093592239630125546466839612225145644335911110028357,5084119701715686570273469425721562743575616428953639913936819698715208126476388775557917771606755771782397201507078483014,5124467356060794516986843162784115772415813819580680630175408805128881711872237983439270786093314607942932651358298418247,21156353386434583710340965523803344613125163129234429784933063280399514152360277874078240701184152327733645873431536856050760,315254232085266466592862688359668025569992708105361905469493020748948322677803794581496273476527428279438505978997833,360820215671353797902874100767345974714637773887570209665591968333686875961578452353306207746111932248460002782436276758586174538,173312846941672109755113189570996999070721336354688448798171721812645944259620348919403256265291279512177358231509998405704330315,11630828274861489636933657062548886593059040200252450199919006666660699969379054195285398813282289956495360197334157081615086497191537740,2582562669242502894328732478250237657130254262843574895350398793608769755950629464834846661402980184830127502651906174029,341189497622158576711108706978943554200632006238799487348615749906228919359828627009958524894896753892601425004454609258723519566,3022383279438629872746268985784142097011270733019741078292442156875801883042531436807837487036406939344775449257683924289122503601231,1419778842146177923113887248965607416387349187417607772554622192652903733209166221410686761058243355234331733394569471788164923370576,173312846941672109755113189570996999070721336354688448798392685547051858013848573924168446049511150182361412540314824180787948625,39665940690084158440009247214644794017984409469222877732838935396703758815178829193854241312971649548062398013681160568286290,21156353386434583802085403871956234123199682294570397172128390447360620833029872469599934026830839299969380417022590212746323,1419778842146258635661256743457551794135053678295443146562160233290728969561313807498443669589093604127484915571376887494110074743892,21156353386435786421033123441520165360532493522512057570298754586438409469515087586080148894676867849500293502506317652274261,410065610163857645307001522600757135947388623783782197199063184710191435290438473618100865570789236191037333912530006,114581259678712073335674977803347121821090316079424546857006639022705103828415385082173002772970754660830434797138780840594560062081679037536243418246231,179011657138002561638909221785799758425040099717608937697338591491853297986361098980736798107138372467335493782074975586233859325139336932443,18217815306500793953028089191936504000869453446074076254136637681031628041872673905027991547333354513061401130998189244338193283535711467,610769579226742023794547883127773873121239520718385460854452788772787573718647765697318641611628141486426667714981222,610769579226742023794547883127773873121239520718385460854452788772787573718647765697318641611628141486426667714981223,315254232085266466592862688359668025569992708105361905469493143414445394626824472608706813933142555597470245727612269,315254232085266466592862688359668025569992708105361905469493143414445394983685401763188811022366747000369568119106926,493794873331195913633094482837434923434001275395852510474256548493179468836330221738316006824838462559855908940262842,2582562669242502894328732344608442462111430439571803854623777320931078047540732731898563194120766405973948756960215150012,11630828274861489546148964343526255955045164543325042872782298152971841782101930844640172767230956942869539317815047324079716065903488466,493794873331195913633261364974749442817771878109051289363309812350263981600916727778250771066012912144223411089026523,493794873331195913633094482834450984015542555542920216985375623452576731931546135433673222963479505577780708687064561,319035490562844057473714137451725630962,1463468873303612212964186907573438663738221316863053288946956155742129752917382671876222988183643946147478070232951785529692616469679926981799423]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 665357131569368807960497381573245446432693973480153876273045656583639436332273888372108685900276083960922258728183958307561062836193806874785501815656076817063969248936342000228322468742556374781477130050610772602609156414582805543305484030896915366844423180504231927928237913689705688314029408552694336777816348224868985320390827350883648033299999175150360386911900090006316052603275582943920775448402103143540195466446885612633735515246268424788341717083233921353828872933862819077721779928265679082237850617754776436616810938735805410693743529228687789306292080765103267175612583389981443373349834352584972211878384163233038024889778766544834201847068695669242756052385203529929703060779066828152561768339106204015543326880720486128980377622041728906758041068617665044469631088080380856501880036077577375217583920125313947403078199666941782728903219013549105133558612924762473604969249606273417997486891585614129998624342106162578299774720332542774711137846749788707241244829598304033032692762745657076350513376719118516106943761312095513587089127514556665358990317820451370596296639030779129469338728631294590956504624896817153796613398023877035734071888157915086392830476120914085046093419054527744637831306756411699135382841230310973743129373558037160527770844200170618307360399446321100501085874786925599275130249848690004126370542819817543192643739650913121330475420498895113316475696402434750582001398227610532338811232884892530393730001780269785011217196322198967411114171412440580506681936895642205805957486924077702103472680070977491286106775817310360608882246609195870816024895696403578636135691894273694040671129834076943742862332898667044182620054584722687832597619930396802186702157998875677971941058347848037610679163763320926702613615316484643342988043049158394037613123595164610036438278312952870310565703760684311108736423321487443514149511477482150323534098903988900520798169731368036202592257989190886136333794771859862418329819995553602431651708123775542422242347051830103600346642430451715317830377950788742996041741948778633010738730243197670931898152450031034225184403490963459802045633255766054839828628873046962074137398277678931815651208259578253114936623008188858411096524946315022770361175734433723724932245860974267501672389729621726772081277327698635694765747621021831402095525407375248909936660418577107462040238316495796286144610240875459412662018533468365334146045344492413479123154314264576526607644281662806682144874005515821888870952074786725721115223176557358944968231726393126977252322865278362622040073241727671379059779176102782502313224987460870765877495528268516801201526568774749734620488615784159498659019889717914489782212329774916939940720423675218363891271284946145773796137192600488828762458309158000096916774870707186846651978298283825721896848762935526288762529445093940641506131756531278661624217554573768824466370669772451146903768306011982074231510210873115754711307014837214326432478746606938082136796201119730028834427517082189437713709869104763203143054567474618089369533657699249010520992146383109308971777643646763098407866149104447313535499299392055857486856987942273226468000908176015763044674714038624703903662)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2582562669242502894328731143042400465469380264799124729606087830851136672782946117724145481536301712723488119198968819212,7358117004203735495106793683969412971782432045542020669109423580679500014407486411442699750697906046029114917,329669314529127008577261581697711353382,315254232085266466592862688359668025569992708105361905469493143414445394626824475932020231941682719338815019517324841,32298552723571063886619654483269459165114004944555566603837765884761462484148645113391,1661650929459774246385899657098984705528796598169566096694881893723605564903279735189058516480465132089670679496722777276726622804141937224953403,21156353386435786421030883696778150545559388751830174063077967348997079341931708327669413967534956502446746076769679529062059,1419778842146177923113887248965607416387349187417607772554622745089195576379146176009620397538992469476983545208906778053776376966925,14012105755649063937172260119108088523677836418250204349639291725112433166436161538793519367344026365680662903709500541108593121027102782360618381272,5009574421429902267217313087180075944406749496633700798402132609147290989292877967979000752313137342997180405,21156353386435786494442997111140010619089599621742168798821439551353966360565870164467769280597080720385252346425808538152952,289791500505637215537536064767609188348,100845367168494861533972238394991802406779627300561584265113599]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 477276964434864030247539380278290967101491899070982066009105578387457645710122201799975429510420084725541035898641974931869845209094867798779873284791372010381203734179720041092428617879580296246204867973623295917141763930267232804640753139792475910171977205445247048301971602589144899319983884295706910515418982989535093067126778846362548410558278005746789750405422234346054821058296402811614122254154708626122126518377195769623992600653479086676826713249885325857820586505174534603438387263014908006416117586458143359388694599419146619092964209069015386187026759044002375564982930174940263603981009045296071357680458579835176949429426301750132608027095183762424723046899199908345438674687577745608490049394517106909805517291071717792703907486758031436451165085489145599795793235188979158733375122270587248218858636439839839265837513949785589892732761265249532238284676995600176052340967300559936109014458153644918470864251051348255150974625722094847901496253267062753732597216010167495834864255476426925015153155162785999168829892934501045601544706015198900506352087719430102185444517448485738839593440725665989375703759666013051698218372471853510875296371969508472252511661960751959439195929468435245235836694319481584076205771533348828855111393151193781522705392449116563857593499137053072735026367471866028588400981614809384345246204571311416712380778352577176440181926473747430658479485250033813861302366337669539966793391614160027458921734839327511030561042688545531386093214373231285490126958026747089841841258676009931593413418627237595866812408315819722887416883735587373921656872549553048573870770802078386834418325983390563916009479150946234529012253633135355820527154808604799986638028496384417950755432751782282360547239154765911889920820118227570450372075359074033836660536527280725544870895429678369408246081888398516560523034120769451218062785199434566252053643740125043493390521837228223897171733387873929170281489651595027143233428730361354544711377328412235816013952769380042084541929370209033539729483766115901757468923642322967216279070237795409521910628905445443224143208308911599213285520837770197445458910516780501826599733612043690933134486097235345421509781398634603536149210398668729928771475503105932516433589534680011186897157720166036218215463856020768393578131032676361522736255479984910524219470077066702165409785679685268342778533989534435784693645469286413907165861169439666829470486326957620606751778297860435040823432862137948567963598397690916226637849345654704611071460442608226070123442575379695995104892201740129905642275405100167333347549681650855065275611255949718766034447043645682777543632009202797482493534948194023834472387391055281586287874665043113895400323988514086780623780174958235359302360803904735313946483209216006034012045259445310534168570830490937736297450002869215310419553606623683701374158261325220)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [13786970875475106152519140201969733830258296294162816378508741108378851851961380084418220076946046185151631297703683988043079407926390592538092351530,11630828274861489546148969304363825066180633177269942815841707884275158613708199384776014990873434414358613367343775428597599025473105977,2582562669242502894328731143042400465469380264799124729606087830851136675706350811244042739895239272202234006445347680394,95279745227666677361544581579135489646369521867502921809732578942407528733916461696658573468417046434260452385011237446526810785745823969457,1512192233804536403075901420985865549751092227096867522169389620919405950524010829468232175666463866211320234850335903801396916220609727433912532,12588402347107885213338414381101056472627581680892792907000921578245159808247052479830336397510462293526664747506019653175886057216041612031769555163,13470597519134818009588830977229572775078048007,38483182627596004222761575050414355893712793697493692903608410787681357004353222900039837860016671828624399249780,918524049489248535624819727707470359305184814716985993191076022515239936694295812773825103997232059207008365836880792512290106329481943369610591902319620469,204451392589833233312392246144316188964578431066369313474876555151413598462987651666227042525052611749366819648265266370810327415,191471522854907591063373395578378024188335582458232,21156353386434583710340965523803344619590608058406170439740459319734107775998014454118259302679845760652395267577212972413305,173312846941672109755113267967805176060534850889736182362505356945881750893865593852505401247994201067967109323780098933882204538,21156353386434583710340975093626040423096093128124542004586676816405384019909610919402428515715959791685872939595451819209083,173312846941672109755113267967805176060534850889751007368430522085027074966539987426207740220718423861431786127582612061761417596,1419778842146177923113887891192260002287901498489022392400359046617752640885646916812554056270931535655191299867272599742440368353661,21156353386434583710340965523803344619590608058406170439740459319734107775998014454118259302679796239423160877749197386920318,173312846941672109755113196295152773456268457067472917209772147573790016451359909686812302810454756187927176807504033219021484415,315254232085266466592862688359668025666335345184894955750412632819027218285790554857824763597517555895444617734238592,15174178148512940018140248376911060262049084642199633392124909270575779019096753471484128441733337446143280088356443996181548135734161793,173312846941672109755113267967805176040163495994251274346534083527001611038907712612634332148187947978331004837262420992382316930,2582562669242502894328731143042400466258619147754659477507380288053476959969404370104556343887623456507013838837360210307,1419778842146177923113887891190020257545723694278464935294784566746550301415318993927986568398587780343474119518903037135653301236100,173312846941672109755113189570996999123686261214463348242353842747261610033744150565913879230954009943147071252139385195088425349,173312846941672109755113189570996999123686261214463348242353842747261810900999682939698321976215552588472386527513608043924402566,2582562669242502894328731143042400466258619147754659477507380288053476959969404370104556506186525247309885930873104216455,2582562669242502894328731143042400466258619147754659477507380288053476959969404370104556506186525248047809750213838614920,1419778842146177923113887891185537213612058174158614173677454597150248629500349897775156601799290133174058100554528620997136363925897,2582562669242502894328732344608442462111430439571803854623777320808412550468426812174438520740833931045351318970148434314,196505756694485160352698822512112518858721245762238928862891524208692980642228876832826801803468035211485987979077343515411857637343804633483,2582562669242502894328731143042400466258619147754659477507380288053470972197196225395300463390857772823554282378068341133,2582562669242502894328731143042400466258619147754659477507380288053470972197196225395300463390857772823554282378068341134,21156353386434583710340974820219699825219602537096696722057420571831200266601519376245324931110657983705612015242601088266639,2582562669242502894328731143042400466258619147754659477507380288053476959969404370104556343887617411435085799539288945040,21156353386434583710340975093726217780827008165247379768565718500906827249123547365452461181267664761765179620283473599771025,21156353386434583710340965523803344613125163129234429784933071510332781378577163282953117380041488751184171064062383000498579,5013511306611747645603279692709831939673527260757206801566842760121835424345332487299096358987867829768380388317493047700,36030132861737791292588981417232406671411277943978727027058121984666919690141888521359948610661122960234530872551148466844054,38483182627596004222761558637654788290252422923489957651828470800523905422009366294160829693451534432370073645472,5013511306611747645603279692905402811636282918939647465828351418766522747409078507856496149034829671890457892142379544994,336451048437870073551110694861322319457615558094249506212846190797081375356593386742795903430433695310102240092137263320650592695,336451048437870073551110694861322586508957983592706450166581551629590913146211314574634882997485820992648111724877088150677205437,41070684623763436859597335640982285850103167208435261530590703884309224070667585234036061096853204758047303922982627722768893,5013511306611747663525065385862105387636913536180965833507856356934799793061865774142263406478002002954071724148448670207]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 7459280969928764381000632189892357931937446016780367425490708065508637070765163489264735572888876363958338145468914860383573617416643176676062398991545586151195883406019734902573636978314512555771718419986092344317614318427591996081746898592029146821735743513873981677994323393731320426475141306641003885729702700177101038055828165728923616640424520278408044154883321751263920101867146583832134860169985126242729709281531077522094043744904558665443750784942610163366258507920091510594949131073147122653159660087728182518454185039753522694828932777694383791556393354422060407015582967553025117450464903515480965580629734398733366062751279411031870245943322243761252325531751785153647136212350969064259336101986943917989225102848206146246578622859796251909297675133211031308913431963231390998782650356011246190650969387939047694063979356205203028928191971175846839459582968591861108476901132369159610619934452087725182635530447089006095386150527065919202926283827802054366257152780855033389669408155215402221164291363348683099053070242577626623698434259837887021878497768279658957823658331940063499483526507526531820049168162073305510765404427560857542847216087096085195073543882998717315656317055768230266121425808371315839190431375198287060338878490921816618173274393481228080503026126981640549310002579682968661692239642290186359344201124523340301174717602993195657577956619240654329371161378959071765852288382062456658875361664006741963350265557824712578830868623337186234557004038250112201441431431277287556186445864219011333833968732048080764916631880678740405576999423394549335178865561443267903221731332529147706224096932614834397475207583200621730042423535760351945423985212338665897961864899552975991984207104616308260361209107173834676816703633051490097549967616242611107168855470011561538728507217258135618594804967382813462744511121775776235701926855983414391738947047172932677661477482699218929228920689912196319202895666103154777963551245270199776529112895672270865210416402766007992495088926983719677882959298629234096193495404203096517409349074766359803402670510054318249005405624791317251360002139800302783584204395562726520038021125420252572099560633167608811616787096581330873195045523297670641899755888892806391393837006630728558211870248299996762096408852987060458776624871730309880027428846861423048507038681666900400140453169808071967574018568049390583038595150729897259989204463890162436334555411827686325336162654013053889652645721051531817269636820378652194178133958798819788113378249760694535812547442111733384783461945234790450881558673259208808132240243508741405124982634249810284431006078528947529199754412297358895430593485797470735611712716849199515223775832336367559053795130453633293272557600835483223100937761383766297929161609524693319488389065681242127878513444049861167750478261841754690720705066662624955520004401015673594298635437149795661348281543572)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2582562669242502894328731143042400465469380264799124729606086826220643817426791732675566491843768594694048568534123000483,2582562669242502894328732244484050153318866669942240910976302868418708143895579384854927738030703050753089824986706850603,2582562669242502894328731143042400465469380264799124729606087830851136675706350811247366053313236931590768853405709480752,2582562669242502894328731143042400465469380264799124729606087629983881143332566368503433738663696532188298437614469493553,1419778842146177923113887891192260002454795857025238999724852903406669942270063700542016172978053391745425596034609150445858702078770,2582562669242502914486982370894792186182197854149229179193369160049344954883367726643664491202557605577669234204294099766,5094206615301963539030027166834929542130513401459391014498610890081689637783103922691332594545426544006560564605050008377,21156353386434583710340965797810464169367367228779113143725683473820814024536596624651831801997332971421670256897688323863354,173312846941672109755113189570996999070721336354688448798171654376573756453767517671736927354099073860065011946869055517968413499,315254232085266469600566278553064681069060589398000078435647675030057882471505853696245620492845481459176883045380924,2582562669242502918968932579269097373462189202406619804855295726961671836006161358634102201741278062050622223654171292477,2582562669242502914488349469551093964940204918706579043732308866833522261316222062320561249237315740065391446901194339135,2582562669242649709600136983060448354847382165497651705994458748900296994859185412902916527073278775310481590090381505344,2582562669242649709597676325995067464914753028440793545302606818584667985053826077961221328971201032288336164949661430593,2582562669242649709599590170379249616409160509169668531703801960911658943198793843155525395061639127264174663779303404354,2582562669242502918968932579269097373462189202406619804855295726961671836006161358634102201741278062050622223654171292483,315254232085266469053753597357309575048439863791217296353195296264652652265596501224085722678100616364067495958655812,315254232085266469053753597357309575048439863791217296353195296264652652265596501224085722678100616364067495958655813,2582562669242502918968932579269093892199534333900124717179558699215791132813105777200080118493439809934143135920542561094,324943386133169425940647497608139677850910344727326640486837863356367287688298641744701658413159904086897427951386900845538947911,315254232085266467139742331024913157110534079506992177817182363573998134612513760226632804599609044018875296404058952,2582562669242502905528003402313959572702771608651805328366189020477534907772244199896787033628131544494413655413918643017,2582562669242502914486982371029253470824628161817972264523078646663276586896437260339531442031345447574432377112967099210,315254232085266468780180374615156039808369469698140495320940361784510198836625801338740337860499943418585379424547660,13986970086309999076686677608827189771931603546116121737113157745496867863983625785782345888173035136011479825468644825002485039481911816001899574093,315254232085266467959961352821526750427284077627339004595755022722751013869589472665158359363225117594713825663365966,315254232085266467959961352818542628750222414676100189824620900158952798272177737630365179299375015227692737787704143,315254232085284388378555840633115503207531967737649199010914387110095989163977380176531744686235975874091234795565904,315254232085266469600566278553062738400168363668929158973740851511151240064666801556724368680435742554891677836882769,38483182627596004389643719824782285811116685272112815294387337240139018776446953708417495237290552279928311755602,315254232085266467959961352818542750300422475720373244873689509447182444389591665981155536382728356271879712747402067,315254232085266467959961352822024073663693864269494386843901843562851470020386820382598823340118277091726359038899028,315254232085266467959961352822024073663693864269494386843901843562851470020386820382598823340118277091726359038899029,2582562669242649709597676325995067962237989438227435700684854965405508085509976875308938769435177925447833177483036963670,315254232085266468780180374615653484594979317384568932618155791912840301104837077406971158920746443959784887759778647,2582562669242649709598223138676263715158374160902161072559960073174996422786508104240161897645858631624298296864629961560,95279745227666000440262804800620404115001743522120971985468600866514533186857222458906995084942680779065088404570836414303000954464238678873,38483182627596004222761575547859142503562026171037501254241006978886260441001220397514660911949053923933865227098,38483182627596004222761575547859142503562026171037501254241006978886260441001220397514660911949053923933865227099,2582562669242502914486982371025163484406843876411842127859270123465002205866162458782950275928292750529957115657623548764,1536580894353880097122019303367686960997630590618796823916804199408030542467028924169379849892849341267247372407535650681189964461240116536521565,21156353386434583710340965523803344613125163129234429784933071510332781402523867744424432885992603584454777977015009168962400,1419778842146177923113887248965607416387349187417607772554622524233296021223095898551175002799955870001926157414728181306156132709217,21156353386435786421019684425420080005137123461765719213474208408354990245271392658706123078401386864735619990536838904394739,1419778842146177923113887891185537213612058174158310602017555494670077201515026760979684738570159488558663098196335745663626435998708,1419778842146177923113887248965607416387349187417607772556432880001450466957170665523945717974209661823633225199266626274243549180918,2582562669242502914488349469551081531859294674038979114069594061110051888809816903255695970984130605646125237765675267063,1710350100767953878022631628446863640494896234723055411628576256826538644962393585103552647889048567793454933041356423316341166269136600117130232,95279745227666000440262804800620404144123619890903786376035735206693713153181327700355810418179050296784606368286027222072064210790560936956,1088960072584519207802452800224665694024702,1419778842146177923113887248965607416387349187417607772554622192679871907399152531039211390136232694765910846651474085507675805823999]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 10836204828281308438858677248915049549315835819248765021274529396369585518266808665891112334387289429204979039461177688787553169716389416289866943882425807227805554213822465843195970978235684211916363227635316331360599959598913786898986527349496182921191706828945386225309535842188274589173470015517295664058081838482102426483301969021444721250003237711396792987907138578745970825361201091655955867020024144218850172028381042976615970499953709542707090396406708667768488314782701311168555886729147709361450906777788174527405896946325851921268359252804305972666657622470674253300690845979952152408145758753152161772434085874426776711204317475528919783522318069952075129438631869614663168045874138997043806342278104715135639989732576182821961521257624790516375970171254239004454371508191443045635829646936877471524409701418317669215741081832304987791496207293414911692254400964446311472923494106864543551683859929482517044221811608564744073069919478140849636887210778218630584801861581589250321683735011875317286638977508857011882429449206169307347525758240111337064189365455576821788815161251250981603422356103144091073902014164527992276694774866886963163034245309940837175083308636499101811596192427573858698566857369544757931698539526602191224847457447138074436643054620022301642578866853772048490406866191737169220833755199710279490367206327747840987519620640768044632906885694088602068063041580126350106430262450153770724622612979947424289366016756990275856852502021429981661641524987105912118499437028407119237353450205239667962862782624842528088187448552993218341392214267455134549485240645757007655661428525364357046623454451163462500099488768211607478015419436117340632180618651510702015295397063917577482565540726022661795075413263644091332825777047542370744330263298420710471956569860608794987467556538463269368812234356565080511316688664651403140327920125870575019134369386198527057161491803778929003340937122664513547901535573803424049089972702967062571035425037051812347435211131195024637002901489910614019961319817369773136126951663211470064649583706136636622284130886273458652962824490792482082940867450074774564711978836949982757957076071633403749998604111103336844640318927576985286597702521938925421811864417928472650521094556187987379844410096763360785818057384039398774805122432930133232954825929108561797658214059820379051833260565700785032960470111215691879765949002431134919715271313055632223212644354044358084870729784122920499328984680661752942597597091334446388134475189090599365483180088129015031818674162076395108755184238228819904127118914478774386604602441028307115377173613967184407750941432229635149378513690020484122966472428240846551739323712802684255230030852655530418368329326037846421730243146748219409411605019675007979759377451787269227386460538151134920183177091788243707164156344608582796711216852077288555254885811903204149072975200007482172795443275682185166922954542819254896523882291654441584357953706)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [95279745227666000440262804800620404115001743522120969498730942726268187458695580430319676415140263923598202884023573359964810014615907972098,98208112352348694505054155106535560728301615558940929800908737997803003615818428372100568200466316175165148145430769417419709438851931158436204947551280,38944762012251852807282780762059853,3515202151245982457558303458464111946880017118496542733867637290139068939527290408530559255211482666615289240343153869075912353547124001560515738049935413720173,2582562669242502894328732344608442462111526782208883387674058240420482629363677976122503104697252696720615607313054676080,315254232085266467959961352821526568168681134529032483313501825199555535176961823935007963160733972209767938040902772,315254232085266466592862830961138308819239551043651085903872745414486981599800987186131068755631546733715431509570980,4842033775645038872071441310365126906649257262013495610956783393130974065090030195708486848369939537011060409509555058085,10739595544759918310273484403231866036407287752635548182443448795659505051177380679268171836688864585213568357852640419789986458115221407763699709351,38483182627596004222761572066474937434992940765200204022683370184944407591553931842334616352553175862159677175208,21156353386434583875495278088789123693418683729201132534669582683284094807316901227944966301119737963305190621601933872444841,21156353386434583710340975093626040423096093128120018434348636391817487136639880611000293540628604599029140027744607025608106,8342092658117236276572417730579210921751570553261998537505610117899429253825621273681300277008592111857680500921418858593144964077951372356468454827,341866418934199790073724785067188371469315539599985260446840556223618380105480056406121582798252633248909164464506355793998755251,6261379316624137017192005180414870567210983032281383615858282994969577396953932691421452711208544699654935079190383968200899552076865234643474715571044835505592,6590970082255246671233356576554473388614267553395783449336072735007640437255196496610129227184883300382455305888400585852267946737686568034275439769757023319493,21156353386434583710340973179881833593204836681171302535085954184018936815962032264735183764849224818993790670577677216363976,315254232085284388378922971564995772608397831028052195485515974715501854214664033930160495745501804354192761342244298,21156353386434583710340967438281931442926006659516639059264078284644807623760263701607065574447369763531610187741010939983336,315254232085266466592862688359668025569992708105361905469493143414445394626824472608706813933142555597490036936914409,315254232085266466592862688359668025673751467092018399214885819391173354714259260976056511079126094813184095269533162,920767215482951936686856547864407436639095426276125114782527247847004385040194331175111863194124241235564265308888183972252260600068181057451500,2582562669242649709599590170379249616226901906226570225182519707714135747720101215506795244665436636118789717891680941549,11630828274862150743344403419399705762878629026302667384465198548714908582916595505943828127041631115019054706033778990521846326796334591]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1630888510444825147157411372083215254399610321805434167133588028862361441239139998291089397102312895347206400659387449567021933489543184565765079332569568509482664475755585823128113098827162934241827373329967313984559139745313930531063503464976038879583133504961163252268891714583771645496081891478477712685485537343975461450435821164609966074556978034556696197086166901281708172641846537286762224695927792668525455022158659145714693458232390524363959419138553844936755758846181694124818515485906667367826883734393197443366011301425337857654175446439813379486415492351570358671555926328264287961748554778969077584840377218901667899335495681806173657760362589766024923846506516934082071205092153458590270941985638747689777133490881062912561239208634402653899911004226578854133275336401302800547347133868797170722250272451583362688839019860073307168978040883549507949849021019404783613003561693201372354413454615394550854078182469708672627043310044332344900672068918890241802163782646299963702302467934170724145140079861254810334767109680533191329232425711824112833256552538040574224271452268307995456872023462781647824033955223233285946079533321414766365754648091567860626034451886197503472493820888494044753480081699166659877893622572852241431502207213155406929928494535982698733066876850359131507828706896026015722792178569138934938571727910560116174515460754197903415224655452991322381309475102891507394574169319449036783021323925213729527986593800262528766054142792250849967519676355145697714834592765672371126553746318866124168808147983460354887488631585288141810032093822466916772717188459253740617002603339096588426227180375120087933597258994112841816880208532904088539240208955721263798486595130954637882892884183511111502084893618003862375755004269847587857011669156040799846613942535165319930100770987166291702787226683921122737306136874913329115558689635193744076523279702823622797763512224174260303385616360859564851502820045003827667666439502037425889374256895567311383489787298693929554654095087839649529737619663081853056263799142640338341122904305517910422367341764479920297878072899658579428713638331701450373776677540971998776286544149682295656985834356222112601857288655100738820107857756113989616466349672995511041217322300463827515460001287418092259120707430112097378420380610891071553942081264294010082942408542250780219555382081551949320118444104251467292461679084379330107674225084026267780586540811217106806961699547516189898972299159846792069357955048339276205764100339898126204104306095518802429282315958956118730974465876542364098239428415774648147649256674100118545564737401831039333124298454713989886185025593927985171374628673329031517799961365959870662498026866052349471041867067545379975265097521027949285755121609619135968664338182391057594074964875909274356962639869056285417052361023736496312339174791813416506)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [204451392589833233312392246144316188964578431066369313474876555151413598462987651666227042525052611749366820386189085711544727235,38483182627596004222761562120010209239260097657555241086266568175821391606481976087410384801610485664206844704500,8925191253242001990347982154872573,1630503092989980809541862653465704214619695721657334834649040165055773902746161651825205156534070400601466644934677848130717652989694,26936040320434881524086893888026368,315254232085266466592862688359668025569992708105361905469493069854659433421020200562531507807525933300891706527430402,315254232085266468233434451171371310748639260433587480079249555437351417827487171329305106305734739274680662627563270,24895646085966682179237454307413123149320893102089895508666650018728634852665809036240511673474077099537431749547138334670809796467341064,1419778842146177926808277241001677869243451900890697628505378906971312645086502141951390805349054969070825138379617256146533020186378,199479435614166851676778180210664386627693551060685394962042700639694172957316473914518868450972235444139683810561227040668527389078108354316,2582562669242502918966471855384846474797633819507468019095433424994848488534437600930566868677081392311205386596256954125,1012224692542990771590614279162905305280712034055097534068831006643552766336073808338882282083900694743337830610017267849903704164520631346509582,22942267014422238691164126011823673995941654410190478579196604091101935986387013436827045679317152575795954461902859553628758022018938639,22942267014422238660886146574356404808446753782804779025741031904604365534480090659537738811244051014240594940134631605571505700179392274,315254232085266467959961352804616485364667885749148182891621066671218841861320275373041235306777602484772199047739155,2582562669242649709598223138676247800814809047729612100328019374908113208189682589113203802798598050520393895796612904725,341866418934199791276435463774332414068436438516368212025920803693155424248351216754994529939584449404100955307013435613872502556,315254232085266466592862688359668025666335345184894955750412632819027218285790554857824763597516817971625278610454302,2582562669242502894328731176490535176924727444919325334927451595925392336979565017657694311767252559987906778940227827487,315254232085266467959961352806109547839977747076170527109815176688580291867018672765086926114240595961483602268632864,42723324545739058210161855512760870849376122016831472921000034481434449667254528541925838099095040230340098453073283248142114,429101825103269340358442660125336804370571555076445812361339875312609258247507901185014256715675733366876118321459136029284812611002368601257454669985331002,1723345525675856762933772138303,315254232085266467959961352805612224603567960434015144861668355848479835671592612061231540777198929950579804424222528,170160737931839273868832528569349125953,11988904749130015689027649360625389168617376135698218991873275261049205048640205561949980032375061024085173256723207938343350756044568674807475976028,2582562669242502905528003402289502210461060921101297622005264461391318584439579594548219839161633587977446206295863572317,315254232085266466592862835035210261488224388782055001942207684199648826386192780960081787100535413026113647974397790,39665940690084158440009247214544665534194497437466151056208340083926423204687393848226585003649073891033280346552907795117919,208410829858311269230621490215812798322804073807939374643359113754436682004473074553193756598809627683916450386481123697741696111934284347233,13720500699921726237041600761777273366437784228863196295239437339410251156094585553862815178549764174276927564197245779650368837003622245,1419778842146177937889941140278277661129159291514336065337885613570980820943640894667436366971088498742785844275104826825988733253484,1419778842146248548748572343545517769575191465577014158047538987115241752286026735946060542466399385730767983688070702892727832524799]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1371672169116543363147607500493342892490616897881648757965455294955799091697178108595922126118293676293493029730553620728493109894132413569721408504294746996443671115309778575405547792909743000181203149738833980915549053408200582407635884732290565340339304175414980293855764386225038329805934290344533441691458331400435898246094316426236378497236028818896478392322151611601239441715201197943090128086870444518491249834148838278508335494281556585452431359024029570193683644602109842110544724405167056043619311231183356109577711868056543644418133692185513143174112408534412897621625678910301021106963705066339703813541702558059930209308293558256279476431030813319722424888469637386146624041471972998369596573793434544102850425270266247421730045754071570288053440454846040772042638442337974574936311038800509851895721858103635975140503366501146686977277875231696195677526466279437450944227951768951375815601781395226038423878546759248768888409890617579790684636669803946145601611592989555275341125928120203848402203353647752725158041479659009121496531955982967793537800327326905505160472003958733497372390851498472816087611944936866552475664343919715021996916010041943990917676958306571596580540354830339631569866365393265766862860269935512668638574467162635447655922887486884775240285494073574495973374478897958738275831938561387612316084908985483497546291726593676311568758267648250800946769358728252596205885508964183779007939878170783822908432911103858250762898835335646311019633978561732961445014369358756929883532260195134197138413019760424235160634491427660238248277349695703291367837483527630428176917654457371297524846432787870937661857764131986437858866936497563935597461378616277140508124463271701778933799045591660275083018339425648845018019431832507271350361335627702647853600192731914845854332842720541569168140279526538239661943613242263711411840051377875023693171172712608120689997173974929511463473622098993211531757310108447095614074288352781151318647981629597747790914788259079540454793595836745514813529900131013250811642204352492224931561754189743095711263771906896679309882495197568733179687464963287230083711585650681597335609801206841543397286121310625081374144339233854877987034447184952687817175076387503168757728215261033385592479396139129791802339188710398413226198300851326962980543931605845254427286826279816698073446239104412542767019644403844416679862293245685146203423896320613317331015265225166626280540858334738586673435894495169711665862767148120089542616361962253640283113342936673734047712131752213802177544169208655173537767464613146376434561562825635196431313176459866805248600627602796840303790188612535675474108625799114259204367087684276528354904278706727815321142158284492746454012900588688079618824141052804727601115552706218367203433212319031405453887680396390261359699964977861616555148654079330163847835176756280370959404305)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [38483182627597918534401081886594092087363794575794254298442224396322507207327765890071626987434845466586328971572,22896839594153763230226813836473465583594112872703119151366660979636025617982046178482845108418358367335557437228237908800039078680705351,2582562669242649709598223138676263717101043053127890143479421979998515329428914943292301418897671041363202582069838461257,581529036347038422503897420,203945132736239060412313225686328304839236756292320424006997196953424976672560535796495014273801351812965459022358762283780626035550669879633,187574362450340742881709444108154213639246765383007168539037333404465180316181656732804863503990240778051490227857662629963817807509018753419,187943051382146979771206778762202232184813180158318629349531861852936898547558898905010909955628614682268330620713819644973298081547811928470,11330145299018160785872955970444751015972518309,315254232085266466592862725035267539425975730285987827835786987420355568380968416015136955910108966542092964280252898,173312846941681962360993254817415863609401307621143028909866662095088999997516844354721935240161229226355194064141277916553132543]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 642277190128957438610701523897022755433698243040041569564799344826265183882689735347180548083164480728060197681918740835906388728323579109257830930198359460468497208811819783406234906084257787671114399015110536318198543710121070474969295073328557808511187432304620779680709456946875587517538405778203866573686949572305337879854602279041645201149714673239602779195091069190136298584259318192235546681038216103821807945234156909641966845454268934868941010045569909387360702479995160314132802872110397940143441194314259821014608980648973619185076255067096846885733281112220330648119385612821342079353599270265841329530453449241417215564993520114199758560654880457077730651474596711256582711989977124620881770778602611947678863139779732329216201360836012271468641530193010533252764028025995577506434100390531845642547383810364265813860626207171687574260351701334495812331800012217998561200845454576268544929690819614748319245410475739962581794109222762123029803652816565835341972001567845988320741430052162371068426026022469722726376882333664533539178717770757022714847389287299456756225061043055720175203871317455886255201333501007800947256846867565123784611864853936849073825181172238362764947541786623603217264257706371987473409312260539532053373750105438893193275183629934545580787538612665727330112147978085182421156043327544875837999431284481097439572963520108659260665961219989173347242110036515471878517576957164675679432390231061881487241138025772604686083220081295421482915669587418009983593820671258638093753981780995293155805824191778490221327960229096040495926965546722860111374703942484098407415974554303302260934588750811483512505467431999925111483785947608206026456692629331012839401212835939819151297812598853895357420489075881561291836755509306649359924040729854980095215898323032096395246742670090437428123000883244214484182464224206035289448199234955272014190201346740194051607523942603229304669044457420012602315632812251683998866265959012652858546393629722705335553908596548417598356286624661749084853145974763987296012323718142554008074759475557394523323131700178789370041163171613521270630727377546856658218031410940028541132543730887026879834883315371778080062029185618626276427580120512836600657246173195504580505682638699189076881469839516922906881291722553942914031497237457833587539512325532595087736998767570094826961493149076279050044814707943255255796980228155873352829835995918940252441453166389056809990078703173457502678992771174566423666929478256257784772581508925646590145218071360404791178287896848573180136480376442368521839238102339005509048436419859750903931095943528142517549918888412351195532922203108330606049782173245852858410013681508044445493311254092194321848150322105863714112654364774912599497031039249980769228708868398388)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4697654129345215359223823075885594272166381897112159512482479523851697484817914034494320309486095378296191876,315254232085266466592862688359668025666335345184894955750412632819027949215015181897528850572219512644188748071943053,315254232085266466592862688359668025666335345184894955750412632819027949215015181897528850572218922294321996745522063,621851393469477971073001363139029060149694936791859546777017600026073042698348816699150603123897700722185900430310288,315254232085284388378689347982940344649660942124069778660182009799257448362394346390943923365411633934302270632082322,3107084638805397163396370616533010784937015300717670231409365734162581632752855819739178673862438655265448067100219390867,3107084638805397163396370616533010784937015300717670231409365734138061704099001598005445121428033708327548241145281756052,208512920462080520704352813798509972276871408381781233956499653373592214834423600636886769926090408874193259805630668406788307862,25440775129188387357253599879859960732764169166007726999034683551552808502633749857433782811786517173971516095353308549139667660136627100,939058710894959703667608094098249864402991166203846388161907993214886485071131115518053354437803795173533812944293198488147829552038721668365213,5318293178828810115930768194463,429101825103269342963660090144544915390627089660222501692826817643929313907139934305394565952064657965149535164695878563264918341162588156276176469864070050,1018321857680326693917531461252345083221627264802490055847852797595145172586135409384924350220775404279502014272634138011858516122788000679705507,1419778842146177923113887248965607416387349187417607772554622192828151614068481049909879973114840663876563333048480642621696913816484,21156353386434583912173337439312650090374418511012140346662082082936906468204033965749114816040199259035306831091534062009254,315254232085266466592862835035210261488211723580542462722629067481495673021463811499994531633928846882105073869110189,1012224692542990771590614279162905305280712034055097534068831006643557290237743954762796305605403269184257452169126525436113740851858822775552948,199479435614166851676778180218180053160856024517589578992304704720688746598930794753994962457081844517001372803141130503276810885915752905653,21156353386434583710340965523803344619590608058406170439740459319734083256072284004628159085647516759052195421096877364460470,315254232085284388378756097577812751539535723962069415603559532559490344964187178174716435525534999552516447637978039,315254232085266466592862688359668025614464108151118174092463981770084385144824821483738141657110695276382449251236792,315254232085266466592862688359668025614462298899723841026910488473443624396264614140227741023297578751632325608586169,315254232085284388378555840641072674990088552466090208470128318083842184896880858739897593193572589471504703204473786,38483182627596004222761580520969956401365857406698422518637651892698971146465128330222223536264625075227061238715,315254232085266466592862835035210261488224388782055001942207684199648826341564067973666865740386906512222383505521596,2528848073885124824046020419567012223223079287752228637474066104617746193657497321104031137874723740802112208698145878724270524316605,38483182627596004222761576542384065123072720163640437344070931089049809396396375221431768539495162866224525851582,2582562669242502894328731143058697749262247246143318494468192321556209757142924304864076269685658853428541440725522430911,2582562669242502894328732344608442462111534203758544694116719374086944697782753615092792602266177281432224256414831459264,2528848073885124824046020419567012223223079299191755840987801906022234169778743975358027528041008527453885406183353657061897647799233,2528848073885124824045268849224386850484929324774632833446004501960849386542513481673381414067412716106806998335590642736755273481154,315254232085284388378555840641072674990088552466090208470128318083842184896880858739897593193572589471504703204473795,38483182627596004222761576542384065123072720163640437344070931089049764767683388806510408390988648974960056974276,315254232085266468233501200766243839188714104861905278582830889953675063226548016379549550672165384291868880192781253,2582562669242502898808769175739792295238819279775623989172689576150001127031893910645033019474322104397064941955404905414,2582562669242502921206216597623760271582635370992282917851759980337656036306201035065735001566888599882671025275694857159,315254232085266469874072743543247839348240464056756899604870632156231681388626374273918110164707123257771462559382472,38483182627596004222761580520969956401365857406698422518637651892698971146465128330222223536264625075227061238729,38483182627596004222761576542384065123072720163640437344070931089049764767683388806510408390988648974960056974282,2582562669242649709600136983060431443064609464589221165977705421621653164084985925138601566424981636539720381519657810892,11630828274861489576412175544776840502832905678239249644174334951400717772255986146522433124660067730981027672732417721954900795923217357,2582562669242649709597676325995052047712165722110242376825120878738633814331823507161321257537952047766702934726266698702,2582562669242649709599590170379237183145991661558970295519804901990665375213651427728943551490891353193009617491692993487,2582562669242502918968932579269081458936365486289426480995561640294797564827963361773498274922692035862978089632932150224,21156353386434583802085403872056358524957616409413329778753196416098642810493263120420862967627416723382417563170559322340305,21156353386434583710340977282045025717847548369662139898902119149925367589429561437795254319307770079164577860494339717839826,5084119701715686570273469425721552796625087615865882287332897450957240231609124278268026330160296774487013423323031911379,324943386133169425940647497608139677818304837912581915906907453187832596546819049018379877765117000341952259097512340587320294356,95279745227665322362052341762439451512236089037152253063987054216209994238052896479517229637190180545427372607475229708805287637871774251989,315254232085266467139742331010987013724979550580040170884182530086264178157027584982893939246863124762063493195217878,2582562669242502905528003402183575343952428731875452066706787171110746814187285132907927088022112944408640704576942619607,341189497622158576711108706978943554200623551075854694974622489050351558299676136013420778487019553720715693774539591936815250392,341189497622158576711163777824031320539803142698606540385099642230807536169351168993436498839337684211308729623619086343708195801,21156353386434583710340965523970226759392047225531999145035242594449499149535956607179219763338818650059411912135855560571866,39665940690084158586824515611412777760770292664245685120134883394553419058267618154874593943535075892006484360385202799885275,1707301518199285922275700452309035960229493434423355694121373649248917837622795909127173027890693192800088926435088565724249082238968014422784988,4842033775645038872071441310356978762743919317668421828203145880486768191515366450705942286572522011812007062684821470173,39665940690084158440009247214644794017982345250130589413449854374593123540181438034375888893393386889493886224313179269348318,39665940690084158586824515611412806279273961347050892878374521125847673778825129477982102849501366853344681047099089367448543,315254232085266467959961352804616485364667885749148182891621066671218841816691562386626313946629095970880934578863072,315254232085284388378555840619189359821977438810697192077914553622362032708491204932792879333490056617279431586724833,4842033775645038872071441310356978762743919317668421828203145880486768191515321821992955871651161863305493171420352592866,39665940690084158440009247214444512623382036094548676655492004597260166709644414381899095535901195019900609620165430410853347,325620307445210640505882514454786905259022583174124171727536383897713244969063589701089721016493762102683792499016361160338422756,2667481558591165567024189558413613507228998469706623229713661702680986166517399908166476448040329032610456221862451997009242870627301,2262671783249526597525741087544404507959963540628147122202002387449001996814277766293378886800177874656047785788469509620877412645862,38483182627596004222761559633394027190326886880644000352162367673540682286573982245656554172072264440089757727720,2582562669242502914486982370894792186182197866814430691732588738666063106575052412320633415289018972079282971790910012393,37682772783713412789968769687314395382061579685974732005731895852528005657245617986888869343185137448199929339787363150314474,2582562669242502894328731243240127065392235904500971391052720714228801065110495294501856925832710806078459627889286560747,341866418934199790073724785067187770714809563563549071461835431009930637661092979805869213098318728327142623767069476388184636396,6261379316624137017192005180414870567210983032281383193791818784642046700727089180603090171406469507533389269760257001486972419192736549173569344638034318048238,2582562669242649709599590170379235690083516351697643273175586707880648013763645729331551505800083890199532906088472099823,315254232085284388378922971564994072639722835032863911862512868850299458461839290800327546441611612095486991551020016,95279745227666000440262804800620404115001196342308853802938039363532515951105673083748767443746625917279689931517319304155951239621662325745,39665940690084158440009247214544637015690768046258061243935236119447580249164049949905355718322743810557279319080108564790258,1243916967761755825429994563074577619796987858127739557218973772013006089497892098893131507987898036999627962415133136909721733238369352029420531,2582562669242649709598223138676263715036823960839570754398399869363240332037755464939881840635012472851413214088539519988,21156353386434583930521326366165228665300530528477994229228539150953648089289037513979842291154520675731946134655464533769206,2262671783249526597525741087546644252702141344838704564473524574755458314544045932624475133100104948975224777668267763363530806508535,780531672905034320789932571870552791316316061195622409942721537624589157302777470532788811523640620649747269011808481954914957540491195867839481,3623239829051780172220206073200633222305617412421811503452943388690263738425382759432331131720978502275474076721615846796886435050143643299969701905409368183845764015963135]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 8265767094725382020021317629560716324902446149441490332066265726750817493440350606923216307085138422949062281899646859100841607714188999132272885811080989429560195409794922942094765767472003551720994542725999648842336157811982310503836438060296305373555682770028669411388375085021987671756087832208108384629729839778620740188851805679736891505736464687031485344292804972825099302070705347536860201121537130142184981178967212390955981938887104728220393458535982440964283353400061171337861180612888176697363463553682176210170147889211674087341209172501034741416533243947102862911291185564432630004987447308911875949386396875372372866915709358598605464444106126290056917133344586603136299946475581343314738963289234661529693097056827719893038299734827454579867822546300702844529479779621858500608865401985414796809279263634411472112006760953931673127332424393081467991024612412163903576960387774964166496600432468085861295233443650418135281425090314890630774356687495582432839693151590676024741210217996070688175721562390358727665518683458002576403587699837170656399356296324950562615627671092130912405513000870304452330658227641922587523762787018490338176942285045240950985622497897816488282139481392291378153241390983991989244201288528646643529341890635327199319837186417512906536197252305305266766691561879585705945288985461950757081995643078022981110880969853382023660718421514432454631252212363004519755325808049545038753718479285038541754575258538126688894774704865587698045973282270850501967644326805499663196900932552880837050846599495192493170866715531457087776224167195891652901994037468962402290434788392420169552423365337334797951529320623721825591330109273519247244675172759171530535414295433376266299100119455987231533184652323051061465524503671239371681155447347625464269748069291674066721403566668278176603139379516444877927558662418970725845336528240020139323957100783633835376396981410612754279271272968648933173748151602310492539511764284178331870681673144903470498206479940012407647655872891527993442255948897235097418273115272220798051959096266825125339088376853908580350061661807185391164264326881336641967619670414640380503906647809777862082076117633733807833253828829132740848792008239479277918052481945291577445233733287715076051054729085123130738814770934004368659312924883590687840582493198108181779759112397683466156977006118926704210457992466344436453763792734374960216248326315086880584396688117916173425458136090993801527719166697033520854480394243637613734604620087889833176496765113319893927561076668083059497154502075784859083127799947503550196060945701979000125981834672282668063894571869922434438540328388753555729865851962095930363139139714660732552497452822028747048654245927708435366009067946127791660892940110007318847737323159311913455229306386331320571559843802585607339693788545044056079902872526397458047397174462467592628676881527482331055136999360558345702217470338113816562277055408269949004569220228584012970154816646165473480200100095205887030395766765283012473766937249405533619338202018587584504620171612589593020529804882103965717413502885230513719224126145086533641889673)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [764297432600612711109004942241957212587740288591861993271711278737389525210744912391846787710976314881684823961754567504299999682823288106161551256179555351,43161997724797493052821381492030491,16876708003264511321536723452804124,1089500885405517821086594612253,21156353386434583710340975093626020051741197598752363766183838893614270818692214432677654597856893564429674162878870148201506,173312846941680731048299617488846520697540922553522989444922269445426109577416772097755688815898850087242641303926988125979655203,3379431305634875803711643341676675987949208432543222068148715135368862047446278547712526395078406499685142894934742907945,2978020564332696831296971946959242894489804140289981690181893241234493024786782026005477731719712210171295103260729332131653788744913,11630828274861489546148964343526255955045164543325042872767467718629885516696223781224764319465737794046149857597392466513833310497651935,38483182627596004222761563114656682058834928013426248515110716237836373093379933595558155229620584423624517205286,2582562669242502894328731143042400466258619147754659477507380288053479953125114484722887307031244038574112954212602199471,38483182627596004222761563114656682058833381968319737379908248376733693201177411211727253831749524776640611204597,243162267814781859539331449796444047695293446775242986039712449715705917564860092086511018130175553758166025633330055690533706812114768659064212978862109919956821222026281637494264,140912771868642811287901126135428267513,38245325908365321082009665655904312251246387307387273066738663585128959593407156570411039503530035618816341639468098818840397994682481889293642572212934157231308286,175395094771447099224452498392223977299217475911167]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 767221698174571805905881140963824963224616330550585158510154706209092956090184804738247798790500889997884104255045956250625057089230313485289042018123403931376022126064193252097816621364765795610216043745210721285086548255853043564560707369092620273530320892103131877086313627731617424498940114072302638513720822210364259033689669903771457584892854272135074801253659230514496846440850875349281948532747231378833200597812103835440704088024222858833671466038397626526877722720860220485095654529955782999873949994711011436558917024038555603393012952291558813194493211796456686291672818091936246073892311144630915446102931368165922505926013478129874888512439856350287084568913341093439279074473973645553774062179255599786519858230698619856598170433363966053228434290722519315954290280507250026720952931928313039315109064635215515778533165752397411209694080727154786220548277922445134256111362171818491930850286473942987193960355745043109317925117577704834211586122485858295101197799564312403117584163249241819581333151541929575755223666867511057205292527830415016021728323383834413547933505011944286248015680207600799068948659147111745121767702320815491448062763033116615333056287634729506844874941272516180449388966451025059319175380249142572954901546706642680475808043204707431874965852996992009413295985007386803883183977376271837628732969674219313236553979438164911684848920024032757200542314435307640632007173234736103071831176831717609924818223946775096776350693882016210528090841342260608800182255151504705312143506756574254771596237114134213830942990414120591717540879260170474602973843684045039535390385835887136381044074921735263717211398432629668398712793700224574204866242545701622553432316026680997683264337134062982328612442914794062716100498340541080628967376870498846830933164673636459741590449597525688135486013920415720204710211297791082290876863332739317887117931920738709006131934963660040989454430201739284116821975041424866311623799816358910140338014312249075809375357149362986834724178742180078177341905378084269147346407539763149023545074356232562804889392690754106838578642687143528367481162578420834641766267649330672215664368026192976274659210612436483670092855323164186494876362427512428552611542853103299867627106887686904663565337225173362185992277875871856990985418281595153849394020715514023770922325485550342828334434976827703020401226196671397716203707466382179515581662288664050918650900946143628944406951577360230020935130121820642622452950789434002627232008304127326366543517164202934434509087772723270008985610148568792931223169095462875593208642846395086171258053525501547107558141621334095691350005545444946661784751892347055676726198126456147788406156365776182382088378183265124946704656754161606702299326938240785706285278962041084168034069947694499028044759591501910458608997067349606238376636813604370066702989)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [98210060329542373336672266707330902570316230568231460588218538420553807582658087271612182018078287730748882858435329529698811908712925328467362979102229,4697654129345215359223823622394614509134934322304655441883331100675499658346851885228279972020329092816682626,1713683183813605255329215078989996725722788833918609331904154552474225708427416741899249402536224562558884711062329429482829185662597,5094206615301963539030027166834928547484040579171677378160376864101741378576124014210269534514032516233891701076581793416,25287973368896251449532424094176452865024204209251519436083672392635318910712550339322398826324274048018618459259452287729296,37765404779812193718022490703950310276241443228889976848651795533091572132288487912647829542391298119437839602577258072620690,1350320194385091615968828152751149896056468,412528235551132300257768962607016111810206107488186287615809953047956792901157049281314257211719543418587748161928853,95279745227665322362052363927120175785479202090826626123700521060378565259896786018193490048967476721089615202021070931602077187960138219432,51293219361784930444836905693630327490851208051297182047237519876209958339461932887293062978677509700849251466058081310551546623549437009286836842988796382944542634,2582562669242649709597129446393152886806754794675932796924633397198030275534401636582099453401229264212553628788822491053,38483182627596004222761558637654788290252864635256152247910866624899091151638323165135048598191064833920396804014,38483182627596004222761558637654788283015417346157695437855284237480911181179992252558294440985435431875503046575,3631604145291800470670229198317595116301718763874200926823584213303229080380874716894176958677820815414979177724904587184,38483182627596004423034814546660624900966077253650546702005723871298225491517321627475507532888243725361410588593,38483182627596004423026666402755286956621003470896909189361517997723561746514777065678090007689190378536676999090,4697654129345215359223825747188715381026105640466116030107135240807979871624453254398103123946891036013477811,315254232085266469600699777742807795280318052525564755980903520543798530862788491657213257413297032589268112967319476,2582562669242502905528003402350629702753615284352213107757958546887041358702790908249846845746731416093447982112103841717,620620080775840645785335623257025487869273390608628208902941583368803739210098173846486701656168704784584926161911735,38483182627596004289519327515989625698850042795415059922385562754670920185179378341750945591323026497601963933624,41649108596454904383680262082390570581130804574689293820144346807904242956503434571950773970875522891571404892925522916523961,41649108596454904383686984597660073308081438317700993699352983670752873067547750121269099209195607179973875089346359636115386,38483182627598191940741679763084638650143730323571434579823553908979740320856089761416343551116353140084378288060,38483182627596004389643719824903836011177729545167864362996625469785136190375304498774578590631596466903271456701,276205051666201977237028941350635315913081486893084365503174119561645751564242891393234727387946809983624856328561745106527436735,4599947849574391209712984580970995530036813926510587403043444317935547565581740476910492155263054746759648150156147277760,315254232085266466592862700590835823412138171936153734259365321561132942518332890022351013803943439126416264999845825,41731740592553685311733982552146944667335151802191048762431082886954423542613889136458639524012629166770004745529268577091522,764328529861344850731445944874862129786496952182786034398415378984624841397349753491588155689266297306321932343781372247174659658513621390219439810770223043,123562584538939303172682407124378089023524418219616398201761597490668614530974603852880387443721093466329385628759534689041361024840387116997,276205051666201977237028941350908722253679363383630928280459542816828407537114982009823624641355876672977516470138680377847431110,38483182627598191940766125192604095646915981928963551709418888251890911250506477120049590156590589338233428099015,38483182627598191940786495552367440507778666385847645491029402935827570613012838524543133969588222705295262072776,315254232085284388378856221970121726458250935248897741152319934325032394435260179395915073400626050818031727207890889,591068576128544784188408363080685884124013588582571023950579331114107445253335178695721264826440322071997004787072970,2582562669242502921206216597432278889807193668027098904935124408075396495274540674038135196988985579782616122689264402379,4697654129345215359223825261521492324593837910600639324227408580206270108589572941445000689220819734711353292,764297432600612711109095797082494163428885127195907471076869268546052939047914249769296173399054111674320440967160700838247990090220526255481566249321873357,95279745227665322362052368851619416708301476992782004850679658846584982319779181973067277432855188234444350016028874271003339795743113330675,315254232085266466592862716888119373326931459897072036168321632391742987572124463144855846962454546175577454985461759]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 3841710216721986272388150133687328643465785406035700147399408317274440476248714285402965015036239270515444089111431009568129061406977729961031116814762894444095293721765868190714506312368756623617533202242278218180820659901429793373990309635714863137017596453300232880954226474747343041328528182598661767130218550652222568165643532081944686344787930347294827748091430405485928243229552733578470959001668449299408032039703683718611315126148272962297277587180700242235165453819482248135178461637211075131864381425395754011939852640842534063355529168124059116464614554588489458715186621593775505328226959835190430081362524600680182971364825528407943571044460775161928192804274754571503381656975248951637747911054451656238063223514933427192024542275388495390830821265937497198419205480999727646948159840209887331184505611019633084510521694391719702160154378641652326787934549690695161297677085934024584808653127059979828741622839867742072534637948802829418757080341624601719338004208599073324668293337443805542807074399351669682555366162308547501774065117440355855310782312991776046545012017040936830050752280674509134387208172859664241282391506074924333497225610704285439983109330255362752735515117674654660624866737850619055520044913341997235803895030824972948612173621521214394078261643545606498397495966191531868276951438758040468672169683091513347764426763575539320413907584138224014059492996011103364572165647843845688227951527111474631117421266582515858101770612892557460115837112748464721490763034895360601839310479211706336079942918423674023528762350273762316761954813013585534811097330074818827176884175444207994587352258610862780902073803761634168684063336011334577261790721383604109516661734256649309189309274266738087317520883345262840162788560280601524731130395654386128350644414637913453332396404422693569544885859604480217135944137278473306920072303089268815959695946312551432505401699156949772053228613839162843211197195784682094557010704520845731819150194498712577296931227122346763517055666702803028911644705503861316247883375423697305131444434212639309982557063828639471823664975206158670661955135457724086210972180750536490253739556682764910206757979673450490740148908932282576508388547369921535393655726759445988344592027546292152511755791991151064421695487389901736749858794968227413785447063456113299276304623425493188682959404264578698417638917400759475543580223412190715009821538296871880288541225988109920004768708173994635824384560111163087818292196597382870511911403173917887410328857232625772118350421372439409761317771429252554635235456753238473391251485098183552545301986948794620553317140121988278413728817339141633098270037133213711862924973689265382678394512925151158977983159911512112161813961457679590591169588342219797953710111499331388798968298259591621217923652019518015900813672707290908676561395054067281558752207649134960188374869998703316318790436467790193029080162209097034161350111728525884418892409302803430432623994289802330591724736)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [573444107586085859280251840318065707051560290174824159238583926251427915627147154080232320622843561886052]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 357 s24 16384 (Replay.Compact.unpack 357 16384 888744398428418140491697955235744630026465399222339811076665761267744507112237630472723747860744452864597402514307789851288841356317517825451255404710776274489396744479268920413593842988002278579097536601845990511282112947977806336279753333938919608492203047198824561313705145340710721113791954856021920149548487384806728013531258717557807980724918336977278340326206481949842084082232295622174211081865294624583646171573670683655911489629629748940453713759769664712497431763189301033026653040780878530405976748880003482152189976456353554650902571996964676238830103259573001666219446457144229581443106235019444216410190430178228528087908858207646143248207672924303369525791889197340436390669004443158975319188354420405916757321637491244676787174976789041623479503420002695298642059415415095602246455685750663698719857671706953694116018594189063061360854485577671255804399625612200453814148771748178634643679790380919839890913936175211868479280516300827501234423922657785258199154630026966135596075811819851894909979741466204109226637290463806958081725626659374805646380641713928188757872105217038428319607897255284850038672017992712674543087777323474604703310208278656444874739315265948167570032971556272925073196450179011248928110004442911790908875181846133860197611301302176914897527795670641330939645706473642095077811572170956575039168213670638034978098476568922373900308921670281982021125768896659765412202876793418090061705216165671199883301049709241497845580625185327693289600095688075712414867570619945036701027726755993087791406580922125355901799672446763037970292344293034023593042207037857803187883690871393492109075511710679476334975281648589861525191141212139331592936813791504268835659461550235580539118989320567269451348932634397349977104222902202649207174719156171155638800633471137684598223905063209422816581624377685501505481423558847223178977646046140075859172571458801459714184969457115491851894482)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 148362148299040398826615901056731521569620709888498933011801190247782433423368 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))) 16740
  rw [show get s25 16740 = 148362148299040398826615901056731521569620709888498933011801190247782433423368 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 148362148299040398826615901056731521569620709888498933011801190247782433423368)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b24 : f 24 = false)
    (b28 : f 28 = false)
    (b32 : f 32 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false)
    (b128 : f 128 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 257 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 148362148299040398826615901056731521569620709888498933011801190247782433423368 < 2^257 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 257, (148362148299040398826615901056731521569620709888498933011801190247782433423368 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=24 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=48 ∨ z.val=56 ∨ z.val=65 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=254 ∨ z.val=256 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b24,b28,b32,b38,b49,b56,b60,b61,b62,b63,b65,b76,b77,b86,b112,b113,b120,b125,b127,b128] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b12 : total t p u 12 = false := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j14.mp (eq.mp z))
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
  have b24 : total t p u 24 = false := by
    have eq : total t p u 24 = true ↔ (∃ i, q i = (fun h : Fin 6 => (23 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 23 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 23 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b28 : total t p u 28 = false := by
    have eq : total t p u 28 = true ↔ (∃ i, q i = (fun h : Fin 6 => (27 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 27 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 27 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j15.mp (eq.mp z))
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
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
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b24 b28 b32 b38 b49 b56 b60 b61 b62 b63 b65 b76 b77 b86 b112 b113 b120 b125 b127 b128
