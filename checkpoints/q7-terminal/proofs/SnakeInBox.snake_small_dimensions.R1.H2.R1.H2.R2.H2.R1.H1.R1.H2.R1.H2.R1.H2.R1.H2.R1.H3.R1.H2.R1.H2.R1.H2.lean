import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4276483))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4399639)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 13745036271623) (leaf 13745036271621))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 42334217707533) (leaf 25839664226311))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 79716807745551) (leaf 79717881618449)))) (.fork (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482904471784551806394269704)) (.fork (leaf 4342033) (leaf 46732801155093))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 24, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 47832447000599))) (.fork (.fork (leaf 30238650327047) (leaf 84114854322197)) (.fork (leaf 84118612484121) (leaf 35737953378329)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (leaf 35736342749201))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 34638307647527)) (.fork (leaf 95111044505643) (leaf 95111849812011)))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95111849844781)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 747768376060085867642511212558))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (leaf 35737416622125)))) (.fork (.fork (leaf 26941189365777) (.fork (leaf 35737416605713) (leaf 32439284441139))) (.fork (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 66528305684533))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 35738356228151)) (.fork (leaf 4210999) (leaf 35737953558581))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 66524279136281))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))) (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 35738222026797) (leaf 35738221977645)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 35738356244535))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (leaf 69823350956079))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 70927023349823) (leaf 35738356228129))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 51132995575877) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4309323)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))) (.fork (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 4391247))) (.fork (.fork (leaf 44535523155985) (leaf 48934106603603)) (.fork (leaf 51133264076821) (leaf 841863304062557166928214392852)))) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 66528305946709)) (.fork (leaf 4342101) (leaf 66528440164439))) (.fork (.fork (leaf 66526426882133) (leaf 66526426882073)) (.fork (leaf 66526426865689) (leaf 851768032564776548909739212824))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342105) (.fork (leaf 67626206978075) (leaf 67626072629275))) (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 69825364418639)))) (.fork (.fork (leaf 4366867) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4276579) (leaf 59930430972003)) (.fork (leaf 64328477483107) (leaf 61029942616163))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 67627146567755))) (.fork (.fork (leaf 68726792233005) (leaf 69826438094895)) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (.fork (leaf 66528440148023) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867666333557036501631032))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4391289) (leaf 69827377979507)))) (.fork (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))) (.fork (.fork (leaf 137997233135739) (leaf 137997233119347)) (.fork (leaf 137997233119339) (leaf 137997233119323))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233119291) (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (leaf 69827243728959)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 69826975227967) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4292991) (leaf 70927023841401))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023808577) (leaf 70926889590849))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4440451)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 81922811273347) (leaf 108311895646339))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 84122371432583))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (leaf 110511187370119))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 128106594902153)) (.fork (leaf 85221614641283) (leaf 85221748859011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 980510172086854270676569718796)))) (.fork (.fork (.fork (leaf 4424077) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912857825423) (.fork (leaf 131405532487823) (leaf 4456847))) (.fork (.fork (leaf 4489615) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (leaf 4456849))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 99516339658901)) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (leaf 4473237))) (.fork (.fork (leaf 4522389) (leaf 100615985504407)) (.fork (leaf 100615582834823) (leaf 118209782161559))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101717107744919) (.fork (leaf 88520954929289) (leaf 88520954912905))) (.fork (.fork (leaf 119307817394313) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 123709622067353))) (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 4538777) (leaf 120407060602907))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102815008776219) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123705863905425) (leaf 124805644050563))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (leaf 105015642808487))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4555175))) (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 129204361732267))) (.fork (.fork (leaf 129205167038635) (leaf 95119232770093)) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 93, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 131403384938639) (leaf 131403384938543)) (.fork (leaf 131403384741935) (leaf 1064700371882249584611597336622)))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 97318390276241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132503030833321) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 134702322573461)) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4473269) (leaf 100617327796375))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135801968320663) (.fork (leaf 135801968320567) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084492905179650891422031331382) (leaf 101717107974313)))) (.fork (.fork (.fork (leaf 101717107974297) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103916399665325) (.fork (leaf 139100905971885) (leaf 105015911309487))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1119166712108040133912984830020) (.fork (leaf 114912724066501) (leaf 119311307448517))) (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4587973) (leaf 118211393167559)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4587975) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 4473289) (leaf 4538825)))) (.fork (.fork (.fork (leaf 4587977) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 4506059))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4424141) (leaf 4440525))) (.fork (.fork (leaf 4489677) (leaf 4587981)) (.fork (leaf 122609439695047) (leaf 131406606491851)))) (.fork (.fork (.fork (leaf 122609439694991) (leaf 131405532684431)) (.fork (leaf 131406606491791) (leaf 132507191877839))) (.fork (.fork (leaf 123709085573325) (leaf 114912858316945)) (.fork (leaf 123709085573321) (leaf 132505178595529))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 123709890961621) (leaf 136905641107669))) (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 123710025179351) (leaf 123709622509769)))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136904298930377))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 122610379350171) (leaf 138003542139035)) (.fork (leaf 122610245001371) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890977997))) (.fork (.fork (leaf 139103322218715) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))) (.fork (.fork (leaf 139103053717661) (leaf 1178595087880760525202285363292)) (.fork (leaf 141304224555229) (leaf 4440541)))) (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))) (.fork (.fork (leaf 4489695) (leaf 141302345441441)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))) (.fork (.fork (leaf 125909316690019) (leaf 129208120270947)) (.fork (leaf 127008828317795) (leaf 127008828055651))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (leaf 135805190037671))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (.fork (leaf 128108608430249) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473321) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 132507192107241))) (.fork (.fork (leaf 141303419363565) (leaf 132507192074449)) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (leaf 138005152948451)))) (.fork (.fork (.fork (leaf 135805995344051) (leaf 138005018599603)) (.fork (leaf 139104933028083) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576181)) (.fork (leaf 139104933028069) (leaf 139104933028053))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 139104664330421) (leaf 1238016210762704572061983604852)))) (.fork (.fork (leaf 141304224751861) (.fork (leaf 4473333) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 135805995245751) (leaf 1242968575345848894931856703606))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555255) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 4588025) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163771))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 139105067245789))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4432411) (leaf 141304224751857))) (.fork (.fork (leaf 141304224751841) (leaf 141304224686305)) (.fork (leaf 141303956250849) (leaf 1267728283084220674327277207680))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489729) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 2007157))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 99515533533201) (leaf 100615045177361)))) (.fork (.fork (.fork (leaf 118207231483921) (leaf 137998441078801)) (.fork (leaf 9664815120) (leaf 12080734260))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 13422911560) (leaf 13691347020))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 26 (by decide))⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 7 42 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14228217940) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16912572540) (leaf 109960827043856)) (.fork (leaf 112159850332176) (leaf 131951059927056)))) (.fork (.fork (leaf 138548129792016) (.fork (leaf 13422977096) (leaf 16107331696))) (.fork (.fork (leaf 16912638076) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 13423108168))))) :=
  ⟨⟨⟨(jointC h 4 1 41 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 61 0 (by decide)),⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13691543628) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (leaf 138550143057966))))) :=
  ⟨⟨⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100067638165556) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 136351522422836)))) (.fork (.fork (leaf 138550545711156) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (leaf 116560447045686))))) :=
  ⟨⟨⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 13423370312) (leaf 13691805772)) (.fork (leaf 13826023502) (leaf 14228676692)))) (.fork (.fork (.fork (leaf 14362894422) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 16913031292))) (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 116561655005256) (leaf 117661166649416))))) :=
  ⟨⟨⟨(jointC h 26 0 55 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 1 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456))) (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (leaf 131955086458956)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 138552156323916) (leaf 131955220676686))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 131955757547606) (leaf 138552827412566))))) :=
  ⟨⟨⟨(jointC h 35 0 55 0 (by decide)),⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 59 0 (by decide)),⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976))) (.fork (.fork (leaf 2236555) (leaf 2629643)) (.fork (leaf 2629771) (leaf 3088395)))) (.fork (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3481739) (leaf 3580043))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4071563) (leaf 4137099))))) :=
  ⟨⟨⟨(jointC h 55 0 59 0 (by decide)),⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938365968) (.fork (leaf 33354285072) (leaf 4071571))) (.fork (.fork (leaf 2236579) (leaf 2629667)) (.fork (leaf 2629795) (leaf 3285155)))) (.fork (.fork (leaf 3350691) (.fork (leaf 3481763) (leaf 3580067))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 3940515) (leaf 4071587))))) :=
  ⟨⟨⟨(endpointC h 7 0 37 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 11 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4169891) (.fork (leaf 18322145326) (leaf 21543370798))) (.fork (.fork (leaf 26912079918) (leaf 30670176302)) (.fork (leaf 30938611758) (leaf 33354530862)))) (.fork (.fork (.fork (leaf 18322194484) (leaf 20335460404)) (.fork (leaf 21543419956) (leaf 25569951796))) (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 28522741812) (leaf 30670225460))))) :=
  ⟨⟨⟨(endpointC h 16 1 61 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938660916) (.fork (leaf 32280838196) (leaf 33354580020))) (.fork (.fork (leaf 18322210870) (leaf 21543436342)) (.fork (leaf 25569968182) (leaf 26912145462)))) (.fork (.fork (leaf 27449016374) (.fork (leaf 28522758198) (leaf 30938677302))) (.fork (.fork (leaf 33354596406) (leaf 2236611)) (.fork (leaf 2482371) (leaf 2629699))))) :=
  ⟨⟨⟨(endpointC h 25 0 37 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 11 1 (by decide)),⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 1 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629827) (.fork (leaf 3121347) (leaf 3137731))) (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3481795) (leaf 3580099)))) (.fork (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (leaf 3940547))) (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 18322358344) (leaf 20335624264))))) :=
  ⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 1 61 0 (by decide)),(endpointC h 32 1 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543583816) (.fork (leaf 22348890184) (leaf 25301680200))) (.fork (.fork (leaf 25570115656) (leaf 25704333384)) (.fork (leaf 26912292936) (leaf 27449163848)))) (.fork (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 29328212040))) (.fork (.fork (leaf 29462429768) (leaf 30938824776)) (.fork (leaf 32281002056) (leaf 33354743880))))) :=
  ⟨⟨⟨(endpointC h 35 0 31 0 (by decide)),⟨(endpointC h 35 0 37 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 62 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 19 1 (by decide)),⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 26 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891614792) (.fork (leaf 34160050248) (leaf 18322391116))) (.fork (.fork (leaf 20335657036) (leaf 20738310220)) (.fork (leaf 20872527948) (leaf 21543616588)))) (.fork (.fork (.fork (leaf 25301712972) (leaf 25704366156)) (.fork (leaf 26912325708) (leaf 27449196620))) (.fork (.fork (leaf 28522938444) (leaf 28791373900)) (.fork (leaf 28925591628) (leaf 29328244812))))) :=
  ⟨⟨⟨(endpointC h 35 0 59 1 (by decide)),⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩,⟨(endpointC h 37 0 26 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 21 1 (by decide))⟩,⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29462462540) (.fork (leaf 32281034828) (leaf 33354776652))) (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 21543632974) (leaf 26912342094)))) (.fork (.fork (leaf 30938873934) (.fork (leaf 33354793038) (leaf 21543682132))) (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30938923092) (leaf 32281100372))))) :=
  ⟨⟨⟨(endpointC h 37 0 26 1 (by decide)),⟨(endpointC h 37 0 47 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354842196) (.fork (leaf 21543698518) (leaf 26912407638))) (.fork (.fork (leaf 28523020374) (leaf 30938939478)) (.fork (leaf 18322686064) (leaf 20335951984)))) (.fork (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (leaf 22483435632))) (.fork (.fork (leaf 22886088816) (leaf 25302007920)) (.fork (leaf 25704661104) (leaf 26912620656))))) :=
  ⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 62 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449491568) (.fork (leaf 27717927024) (leaf 28523233392))) (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 30670717040) (leaf 30939152496)))) (.fork (.fork (.fork (leaf 31476023408) (leaf 32281329776)) (.fork (leaf 33355071600) (leaf 33891942512))) (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 21543977080) (leaf 26912686200))))) :=
  ⟨⟨⟨(endpointC h 55 0 11 1 (by decide)),⟨(endpointC h 55 0 13 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩,⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449557112) (.fork (leaf 28523298936) (leaf 30670782584))) (.fork (.fork (leaf 30939218040) (leaf 32281395320)) (.fork (leaf 33355137144) (leaf 20336050300)))) (.fork (.fork (.fork (leaf 20738703484) (leaf 21544009852)) (.fork (leaf 25302106236) (leaf 26912718972))) (.fork (.fork (leaf 28523331708) (leaf 30670815356)) (.fork (leaf 30939250812) (leaf 33355169916))))) :=
  ⟨⟨⟨(endpointC h 59 0 11 1 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4276483))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4399639)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 13745036271623) (leaf 13745036271621))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 42334217707533) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 79716807745551) (leaf 79717881618449)))) (.fork (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482904471784551806394269704)) (.fork (leaf 4342033) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 47832447000599))) (.fork (.fork (leaf 30238650327047) (leaf 84114854322197)) (.fork (leaf 84118612484121) (leaf 35737953378329)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (leaf 35736342749201))))) (.fork (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 34638307647527)) (.fork (leaf 95111044505643) (leaf 95111849812011)))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95111849844781)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 747768376060085867642511212558))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (leaf 35737416622125)))) (.fork (.fork (leaf 26941189365777) (.fork (leaf 35737416605713) (leaf 32439284441139))) (.fork (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))))) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 66528305684533))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 35738356228151)) (.fork (leaf 4210999) (leaf 35737953558581))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 66524279136281)))))) (.fork (.fork (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))) (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 35738222026797) (leaf 35738221977645)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 35738356244535))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 70927023349823) (leaf 35738356228129))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 51132995575877) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4309323)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))) (.fork (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))) (.fork (.fork (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 4391247))) (.fork (.fork (leaf 44535523155985) (leaf 48934106603603)) (.fork (leaf 51133264076821) (leaf 841863304062557166928214392852)))) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 66528305946709)) (.fork (leaf 4342101) (leaf 66528440164439))) (.fork (.fork (leaf 66526426882133) (leaf 66526426882073)) (.fork (leaf 66526426865689) (leaf 851768032564776548909739212824)))))) (.fork (.fork (.fork (.fork (leaf 4342105) (.fork (leaf 67626206978075) (leaf 67626072629275))) (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 69825364418639)))) (.fork (.fork (leaf 4366867) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4276579) (leaf 59930430972003)) (.fork (leaf 64328477483107) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 67627146567755))) (.fork (.fork (leaf 68726792233005) (leaf 69826438094895)) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (.fork (leaf 66528440148023) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867666333557036501631032))))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4391289) (leaf 69827377979507)))) (.fork (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))) (.fork (.fork (leaf 137997233135739) (leaf 137997233119347)) (.fork (leaf 137997233119339) (leaf 137997233119323))))) (.fork (.fork (.fork (leaf 137997233119291) (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (leaf 69827243728959)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 69826975227967) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4292991) (leaf 70927023841401)))))) (.fork (.fork (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023808577) (leaf 70926889590849))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4440451)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 81922811273347) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 84122371432583))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (leaf 110511187370119))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 128106594902153)) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 980510172086854270676569718796)))) (.fork (.fork (.fork (leaf 4424077) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)))))) (.fork (.fork (.fork (.fork (leaf 114912857825423) (.fork (leaf 131405532487823) (leaf 4456847))) (.fork (.fork (leaf 4489615) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 99516339658901)) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (leaf 4473237))) (.fork (.fork (leaf 4522389) (leaf 100615985504407)) (.fork (leaf 100615582834823) (leaf 118209782161559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101717107744919) (.fork (leaf 88520954929289) (leaf 88520954912905))) (.fork (.fork (leaf 119307817394313) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 123709622067353))) (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 4538777) (leaf 120407060602907))))) (.fork (.fork (.fork (leaf 102815008776219) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123705863905425) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)) (.fork (leaf 101717107876007) (leaf 105015642808487))))) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4555175))) (.fork (.fork (leaf 128104447385737) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 129204361732267))) (.fork (.fork (leaf 129205167038635) (leaf 95119232770093)) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))))) (.fork (.fork (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 131403384938639) (leaf 131403384938543)) (.fork (leaf 131403384741935) (leaf 1064700371882249584611597336622)))) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 97318390276241)))))) (.fork (.fork (.fork (.fork (leaf 132503030833321) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 134702322573461)) (.fork (leaf 134702322327605) (leaf 1079557465668652625654730358836)))) (.fork (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4473269) (leaf 100617327796375))))) (.fork (.fork (.fork (leaf 135801968320663) (.fork (leaf 135801968320567) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084492905179650891422031331382) (leaf 101717107974313)))) (.fork (.fork (.fork (leaf 101717107974297) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103916399665325) (.fork (leaf 139100905971885) (leaf 105015911309487))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860))))) (.fork (.fork (.fork (leaf 1119166712108040133912984830020) (.fork (leaf 114912724066501) (leaf 119311307448517))) (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4587973) (leaf 118211393167559)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4587975) (leaf 1129071441495734758279226654792)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 4473289) (leaf 4538825)))) (.fork (.fork (.fork (leaf 4587977) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 4506059))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4424141) (leaf 4440525))) (.fork (.fork (leaf 4489677) (leaf 4587981)) (.fork (leaf 122609439695047) (leaf 131406606491851)))) (.fork (.fork (.fork (leaf 122609439694991) (leaf 131405532684431)) (.fork (leaf 131406606491791) (leaf 132507191877839))) (.fork (.fork (leaf 123709085573325) (leaf 114912858316945)) (.fork (leaf 123709085573321) (leaf 132505178595529)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 123709890961621) (leaf 136905641107669))) (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 123710025179351) (leaf 123709622509769)))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 122610379350171) (leaf 138003542139035)) (.fork (leaf 122610245001371) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890977997))) (.fork (.fork (leaf 139103322218715) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))) (.fork (.fork (leaf 139103053717661) (leaf 1178595087880760525202285363292)) (.fork (leaf 141304224555229) (leaf 4440541)))) (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))) (.fork (.fork (leaf 4489695) (leaf 141302345441441)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))) (.fork (.fork (leaf 125909316690019) (leaf 129208120270947)) (.fork (leaf 127008828317795) (leaf 127008828055651))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (.fork (leaf 128108608430249) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520))))) (.fork (.fork (.fork (leaf 4473321) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 132507192107241))) (.fork (.fork (leaf 141303419363565) (leaf 132507192074449)) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (leaf 138005152948451)))) (.fork (.fork (.fork (leaf 135805995344051) (leaf 138005018599603)) (.fork (leaf 139104933028083) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576181)) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 139104664330421) (leaf 1238016210762704572061983604852)))) (.fork (.fork (leaf 141304224751861) (.fork (leaf 4473333) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 135805995245751) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (leaf 4555255) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 4588025) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 139105067245789))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4432411) (leaf 141304224751857))) (.fork (.fork (leaf 141304224751841) (leaf 141304224686305)) (.fork (leaf 141303956250849) (leaf 1267728283084220674327277207680))))) (.fork (.fork (.fork (leaf 4489729) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))) (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 99515533533201) (leaf 100615045177361)))) (.fork (.fork (.fork (leaf 118207231483921) (leaf 137998441078801)) (.fork (leaf 9664815120) (leaf 12080734260))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 13422911560) (leaf 13691347020))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228217940) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16912572540) (leaf 109960827043856)) (.fork (leaf 112159850332176) (leaf 131951059927056)))) (.fork (.fork (leaf 138548129792016) (.fork (leaf 13422977096) (leaf 16107331696))) (.fork (.fork (leaf 16912638076) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13691543628) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (leaf 138550143057966)))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 136351522422836)))) (.fork (.fork (leaf 138550545711156) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 13423370312) (leaf 13691805772)) (.fork (leaf 13826023502) (leaf 14228676692)))) (.fork (.fork (.fork (leaf 14362894422) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 16913031292))) (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 116561655005256) (leaf 117661166649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456))) (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (leaf 131955086458956)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 138552156323916) (leaf 131955220676686))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 131955757547606) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976))) (.fork (.fork (leaf 2236555) (leaf 2629643)) (.fork (leaf 2629771) (leaf 3088395)))) (.fork (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3481739) (leaf 3580043))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4071563) (leaf 4137099)))))) (.fork (.fork (.fork (.fork (leaf 30938365968) (.fork (leaf 33354285072) (leaf 4071571))) (.fork (.fork (leaf 2236579) (leaf 2629667)) (.fork (leaf 2629795) (leaf 3285155)))) (.fork (.fork (leaf 3350691) (.fork (leaf 3481763) (leaf 3580067))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 3940515) (leaf 4071587))))) (.fork (.fork (.fork (leaf 4169891) (.fork (leaf 18322145326) (leaf 21543370798))) (.fork (.fork (leaf 26912079918) (leaf 30670176302)) (.fork (leaf 30938611758) (leaf 33354530862)))) (.fork (.fork (.fork (leaf 18322194484) (leaf 20335460404)) (.fork (leaf 21543419956) (leaf 25569951796))) (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 28522741812) (leaf 30670225460)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30938660916) (.fork (leaf 32280838196) (leaf 33354580020))) (.fork (.fork (leaf 18322210870) (leaf 21543436342)) (.fork (leaf 25569968182) (leaf 26912145462)))) (.fork (.fork (leaf 27449016374) (.fork (leaf 28522758198) (leaf 30938677302))) (.fork (.fork (leaf 33354596406) (leaf 2236611)) (.fork (leaf 2482371) (leaf 2629699))))) (.fork (.fork (.fork (leaf 2629827) (.fork (leaf 3121347) (leaf 3137731))) (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3481795) (leaf 3580099)))) (.fork (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (leaf 3940547))) (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 18322358344) (leaf 20335624264)))))) (.fork (.fork (.fork (.fork (leaf 21543583816) (.fork (leaf 22348890184) (leaf 25301680200))) (.fork (.fork (leaf 25570115656) (leaf 25704333384)) (.fork (leaf 26912292936) (leaf 27449163848)))) (.fork (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 29328212040))) (.fork (.fork (leaf 29462429768) (leaf 30938824776)) (.fork (leaf 32281002056) (leaf 33354743880))))) (.fork (.fork (.fork (leaf 33891614792) (.fork (leaf 34160050248) (leaf 18322391116))) (.fork (.fork (leaf 20335657036) (leaf 20738310220)) (.fork (leaf 20872527948) (leaf 21543616588)))) (.fork (.fork (.fork (leaf 25301712972) (leaf 25704366156)) (.fork (leaf 26912325708) (leaf 27449196620))) (.fork (.fork (leaf 28522938444) (leaf 28791373900)) (.fork (leaf 28925591628) (leaf 29328244812))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29462462540) (.fork (leaf 32281034828) (leaf 33354776652))) (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 21543632974) (leaf 26912342094)))) (.fork (.fork (leaf 30938873934) (.fork (leaf 33354793038) (leaf 21543682132))) (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30938923092) (leaf 32281100372))))) (.fork (.fork (.fork (leaf 33354842196) (.fork (leaf 21543698518) (leaf 26912407638))) (.fork (.fork (leaf 28523020374) (leaf 30938939478)) (.fork (leaf 18322686064) (leaf 20335951984)))) (.fork (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (leaf 22483435632))) (.fork (.fork (leaf 22886088816) (leaf 25302007920)) (.fork (leaf 25704661104) (leaf 26912620656)))))) (.fork (.fork (.fork (.fork (leaf 27449491568) (.fork (leaf 27717927024) (leaf 28523233392))) (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 30670717040) (leaf 30939152496)))) (.fork (.fork (.fork (leaf 31476023408) (leaf 32281329776)) (.fork (leaf 33355071600) (leaf 33891942512))) (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 21543977080) (leaf 26912686200))))) (.fork (.fork (.fork (leaf 27449557112) (.fork (leaf 28523298936) (leaf 30670782584))) (.fork (.fork (leaf 30939218040) (leaf 32281395320)) (.fork (leaf 33355137144) (leaf 20336050300)))) (.fork (.fork (.fork (leaf 20738703484) (leaf 21544009852)) (.fork (leaf 25302106236) (leaf 26912718972))) (.fork (.fork (leaf 28523331708) (leaf 30670815356)) (.fork (leaf 30939250812) (leaf 33355169916)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290167876593017188353740800,200727545178449032575217684647669960708,43567507215594198805125342282715147,38944762041267400733681391961640974,42512821916204311943080085215842320,180786690887057399296261342489443831826,206045106109574001498458168018311352339,180786690887057399296261375476134842389,32886730854116157514563312765433374896712696565786,25151990491887668129870123727786013,40161567950068951842328705229721633,22068687851214777970012097658523687,204715716399240931661029344854877540393,4753999269073820604872522731568,3169205089899514502266808700977,140940972083,281815159004971260743622292214492958775,24989711405599679413259709092335673,147387617338,139865002047,149533528132,136650199110,310729357443093595971653705,281811264772426257750606996552715341902,16227651028448488187694398508830802,24990355211791360266338923818127443,1484759985806680735895459857299617038740705919328587863,3268289863133344097525284802650,26854801702185222375792807223038044,34388352219162156208223,303083537579696611855188474320744878176,3169281252668872079474821173355,25962752021863400093065534578921582,265862476112590165051119559366939250804,3169205088866370713557492830331,2177964678688214697677821434983189379027068,34401264525765547754731697400451198,24990355211791360284353322327609476,2308641084901010426155525582032168899842181,751328401830199965595201289394025873053751355124289670,43242750948432238402841872903016584,329669314608361220000863092695000158345,271180037251692689122488069898568994954,3723878398533908730527130325140,4753999269073712500876392763542,265862475835286759219624245176182509726,265862232723678548598829143839681810592,32454242362093741088905258800255139,25962752089563983969351706162401446,289791500535351403257753963260164870313,227087776705346771934503367872401878790019019012205926141423066193858358677675,40242836246231324739646833957540012,148459851949,227085899214601624962135527708554100885063798854657164644297881723928137961647,289791500822561956476607493682885169329,38944762046103104066176506045403315,311059148824479106845913790120268009652,34887794776707811614253449079099574,25962752089563983807211123655053496,904032306555553959086944797447808493758212629883982011,3961659608259324773984574607552,281815565128544398711162796566763540674,329669314529129430118844100839923421385,111889216507155160372732961191120031959624322632242127930921162,329669314529127012267078770800868200651,44542568424457712653901311507501261,329669314529127007691781828566540882126,1644360053834124851059899494347431228149967,41945152189828673927506035142103250,15361086232225998928984895982716549686173731449016523740986931424387801143630532710613,30830530399281991810323858977591512,30506011848044368562085525836173531,34400779250852148744550678072135901,110282278462896170097190999098778869357102119638459335095619808,30830530399284353119650679734309090,2373977959347879584934389398718513078210789,24502874109260193320881697697501416,24502874146735860711267074377715945,5031294213457524220588436394222,265862475865002157194043504385235357939,25962752089563983933327306921513206,180786690887057403723516010550748516604,25962752096817538833002882751959296,110081411207372565902413397141945383803124402919060925990572298,110884880229502061040184378188115965104385504415952322408222987,45110475893359959425771834543509772,45434994447018386152554990564086029,138791063822,138791325967,138792112400,138793685265,41944676733798531495709248820711698,41944914447302065171209562179834131,139867361556,145237446933,145239281942,145239806231,108675340418637179821649037006437706754579916644676542260318488,108675340418645949411314180311146866525917475299500982259683609,146312433946,146312958235,109478809440766674959420018052608288055841018141567938677969180,42593713841115384949275560861864221,143085048094,143087276319,143087407392,43242988661935772078342186262139169,144160362786,147384471843,147385389348,147384996133,147386044710,147385913639,147387486504,147384340778,147387093291,148457951532,148461097261,111085747485025665234961980144949450658363221135350731513270574,149531955503,149531693360,149534314801,150605435186,150606221619,112692685529284655510503942237290613260885424129133524348571956,44542112777886345611356556604084533,159525209876696388606557190382930497846,156865455810931268328535888691189911863,37191878787283050467640,25963197756440607443559670334099769,9906802540369695852367326750841961072115322845859022115130,40242806545342526425211840545427772,32291636424574613711617968346075453,3169281252668908119266956415294,3169281252668872081673844429119,3723878398533908730527935631680,3723878398533872701730916667713,3723878398533908756916214698306,5070913132336882697309108834627,4952064843050818288247934423364,3763492480381300689683561189701,3723878398533908756920510714182,4753961791930654664802058637639,4753999269073784576075503767880,3941850147122770305940413681993,3307908780684068547398021353802,3406927058127680724413459468619,4991683760158784831759117455692,4991683760158820860556136419661,3723878398533908756920509665614,5031297842006212819711761977679,4991683760158820886948710453585,4991683760158820886944415486290,4991683760158820886948711502163,4555904681762703998716461060438,4555904683533645479585176228183,4753999269073820613670764810584,4753999269073820613668615754073,4892646137688395506226247962970,4833217762395335503453115126107,4714380351523042100809141457246,4734189810298395324043813130591,3169281252668908119269104423264,3307908780684086572792722690402,4555904683533645479586786840931,4476666848432160529054062219622,4476666848432160535651939324263,281816538773338265745710202053815701864,25962722379003041012127721604518249,4555904684271605314527447880042,3307929330356966659838521577835,34401264525766285732600836907077996,40891843652658051479112226904379757,40891873368057206489992155247579503,30506011840789484866328297576567152,980096303299369373084565040304934219288945,227085899052841942548824622552066597044550382737842307506527059227510930084210,175400714450346771851381695739424308123924785664371,265862475865004575045682733644121641333,30506011848043777960030395153748343,281815240302981611722361493741374804352,30506011848043778176203183173144961,303082807254490927556011996220332708226,38944771949623418457329287430148483,99640556391156837014599531520711254150948549623780150090404228,2341300877963929563555027906908830953804165,285803330275256584802972368094839116167,30830976061325863755319075576910218,108675340418639738386167447150558811398480995320333346309149068,32846388320411448222063445323130338637201659127068197121919244454950633458465619841424,265862395022569459069324686621476655506,30506011840787713996911619969028499,37321812696675042520708286523019669,265863855375867962913309200399693517206,37321812696675042628810070742700440,96427563187681249660379117067344543429179911622976408907059613,372203474579307724337596985681841820063,1860303067543250274649454472588278310502558750597984485847940990974519717176545696,38944762012251852933385782236811681,329669314529127008725412001644814012834,38944762046103104066194100110496164,212690516020836410021178806148493480357,227085899025881995680708626556130030898937834448763287805661913166316682219942,110081460325054470423318112277666919033952170444636329796178343,329669314529127012119036443856387707306,25962752094399687247816819930993067,25962752094399687247816819124769196,25962752094407951443202838046871981,903432425168066385196723480517837154933597877295579904521317650862,30506011840787713978897221459546543,253903155390880393487528392235268411824,38944762046103104012139907586724273,25962752094399687139712835882324402,369545424097214182039934114227874369972,27720473652936128506487952822138473069497076134524411976929461573553230265,27720514092855124601906893499108373367746161831973236322133349719200764346,27720487132912073601373962191192981593884782762462077502105401856878711228,25962752021863695313050305719439805,38944762046106646003185838929744318,25962752096817538851017283140587967,281815159004980933183323050757386932672,112692685529284655510503942237858560349913557131245990030086594,7387441749875476353007358845495808612067821952967779551615857729999299,22068687921332918247471179847045572,265862475865002155865607695309296112069,36997412994932088985341109347815879,3288099320875715681430851162568,41216391921715633288841700593537482,34238985495089327422093531833012683,37159860451945310204367207345000909,281815159004971260741442338887001477583,110884880229503158013911475301136289846200765779552807376130513,27720514092859142535570665224191904949858608852141830364474491268269085139,281815159004974888111430989679873495508,38944732330706457938591391767597525,303084186616800300898129499820508058070,372204042546194121397460360335843201496,25962752021863400093087530986475993,4991680133381362016668612301275,4728248039213607473803321072649480717419745756,37322139518890485843187749662101983,281815159173344405303593612030386639328,229802647823579706894175098111849085365356219252747096592365356528276825444835,303082807254484882779267842521732223461,3114405128404368115794575498863585692045426701708126654951,303082807254493345407687254275701084648,40891873368057206490011954241606121,7405832655303098032860191660972618321080153553078332101098,25962752096817538850999688806535659,47489730822237565450709589855320293242477733425583309436134607643176473074,37321971167507623768772758745551347,285803329839493228493781202322612228596,27098388731364037204309177681875445,903432425168066385196723480517836587016219410105426918653215117814,30506011845625926573037906215735800,7400918426976946947103481877732524374936298337289881855822289917186553,212690516020829156466243086382749716986,41216391921714895419063365491626491,4555925234239507208155616023037,3723878398533350242383841366527]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 867059974667497588635405184003627658499849098486428944788177139385375957705376864201851021620370775141246047600598716559699014011192176527735883586964867932580785165048685915105930900161900968853705767539088831321219608022454734197842849124138487308439210221750882689230645812785213404213975585473313538186942905612755113554423283797009157713176346563108254787491911959538850973261601344051698711710585041729284491907056047587022560473105852262314965441429111557373853774987372012843392983860209789359771979626836680640234914737376239478552131117476839781698809977257298306094508961758818383486069733429478328873776311100339970861170789882211098135374811812095494290028069134421294446411443882555085101577878441920640575266496040739156309671908056017233159621960062546127961889009763800492980822492705666408508363668724320058755882837275971905932722811734836318693975288830646955226204819358874771950404006473549639321903107193419813678797978525441360514353042088776353922287447283065937125539845339924640079593044267127734416354933409789113232783092338306280661109342111907081725452322957493940801542775377929113200897946628340263677424979348364993786063461517581394137962260013413722477493168309896958772546567658539964912499260618326451220033839138762350685328911456063763437827615957054687241719827090202593748400765564188077367158132709550678461063082318530262873926426922350051007537498106057379323282860114437424106066947413202335532128081198032822904165098934786322732615501751345009843004060085272889741710929577132987936457567403701420949475215236267702215977289299212348363937517220484681881987922641297609512174014776037171926935712173878508104342149589785154307659962075213467292407744912339144917008816612263064391766319508048622570776331551337046713939414106013644008112645871044325710053088106902044767050686154885891333941590553608461776553979752553486953633204537309176577377576488222031831346316903171130820850385972114149801106409593864683079701820683707408346097235630325774771124567800379656918029625909870481583657796682690988668365991462047638022454824809605604635161076151351262162959498288572764454025826331028937460009009181566165121405912658431878415388082475646752044846579885904344987706753459448850665240462127759555053491643022865880039955767212750228056696765578330962648927972670970434237928181811226750453223309977958189963842375836752768736184576410038019383255481151791220743832877872536339080941395318341519137899544572133772685225007285491582885113798657005818045275142338195922559145567840309233647099454006238215038054280604443770699529741265914541792296759145998688226532775439491719093383957333013472476825647121193579311962593227319824505281608468772608801090955947491544541129402820974301251087811364089573599459767455550348114553226714236305236065016055558813915805535471949398626735892923943211380031695544183329609826600068682771576438797214570604977572514229138757348362189963131682799569579280317126346229337892935287660492458001311306460294200028615116905040472533784501924120234175431643957872340514575634947675759973943717517625123899561483337852736681000348652700815426596151820993278377476527588552620261813422181585128834370457116657736456324491714734985108822477220846129682575885764570976265794895597545414962091989615303429761177763901171612694788507562220223151671588359283780534756569424888484965563740165695051221435307976490975308406129517987459621995369145424781024565124582226672745495728258800959193387623215244971329393081490948949280345433431620683874135322849169844066118930356697816805201813342092128953337355483930172608445569055207993427280074255286345976643141063967378758619084816360711293794706975987272746777576452187794136442931052605917131119235077009164421873100005285948595069351362835394172723012054614126862287642041290142702784406047838986243469542304618588814750695553199155207748452710076318962920564314968586248692382967876296354882096223009791684352752976804533955249243656332900447176841728845812907641031830517070416521824307762380382435619451316509000186348420688803332235083098142632783907016259928855000006076266665377690579236410459166096379070037356169223265046739317003516458998461663674245203164870015453070)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25962752021863252519134941309997569,212690516020836418285482280756957942274,34401432955729326045929113350574596,22068687851214777970012093631697415,329669314529122175530854708355058373131,25962128096456232452716146101064206,329669314529127008725411999445253886479,3049094187148236516265884678856758157971984,253903155380974455616898176337311633937,30830520495764334128664042811560466,329669071219445975590504187168913101332,329669314647975300667699457731209990677,329669071219445975590522201567422583318,11330096293040006539402480719477573655202959895,789918928026243344129705681631142200351380903371430574218779464221,110282278462896170097190999099995853553447106094138112818287135,2989205819798077798507227785252851453858336,108679018485768623777194330125428756026550791042611212431135265,138253991962742876746046859520825102883,903432425168045425436188664627166600227218369829519912857386619429,890268388709475777098948911166707796187356482904451273950597747239,2337505251030925999026462626346,271177440806128794813758718816857887275,291120891097433160043116039172976742956,343615741612568149783125404800753406510,159521477319078196647846131822777864753,289791500535351403996074101564446773811,99837181247065636747838266018300533313429191060340324800139833,12187155905177335608663115175488680247416997747220428362300,2308641085631187082661297712012207502660158,337644682622696886934710375181049500224,2308629782487614741473922008970908514128450,25962128096455789640779783964758596,303083537579696609788990885333387448901,33332055543467880570724163451433812881294141597561062215873125768046283040321952813641,923178479855920857702583110708526010030498024536636429193542111819,4068854436458481505103128825757590887729660288943576711733500181904975121387622989,303083537411327093925120062428417364560,25962752096817538851017280993006162,212686865177196978851373818865549480531,200727545634048443732645679314963468885,303083537579696611560004540344373088854,25962752096817538850997489246409304,157129178440825475785569305188822543174088672088666,329668097554835392536229035534836044380,30506011840789780536655439535542877,30506011845625926573000522282570334,281811264772427466086040704641112740454,281815889340088927395115333149443494505,1727531350757202743951778721555559350604578538420578817524917633311222629608128968115059167854,34400957516636542958292661924270703,329669314529127012710359081528814211696,354244615769565360657607717522465985138,27720446671596897431088876358680451626761428173551461394135950876876214902,291120891097433160043116065561255809655,30830530399283615249872344632398456,2700651024622568841397317967286723029668473,271175493397689143943090824959410082428,281816538377193826839723596556755276415,3723878398533908730527935533697,30506011848043778176200975827374722,383605470846563097709754645347400129687009879403138168919693033952287806198407,25962742186043669632272908510728840,252563705030939839788697532302248219273,25962752089563983933305310782460554,99640555960142467707419937048280584291007287312212905751220878,30506011848044368562078928765489808,281815159173344405303521543444453659281,41216391921714895004714603023602322,40891873363220765341737700790407830,206045106109574001941288112178397483671,25962752096817538760938691644265113,112692685529284655510503942238507597457230410584812302071239323,507541840941524600716308087636921905393095296470873920982767187633852963361437,212690516010925636152086164764332397214,30830520495764333570149508827222687,2308629782568744379888528690664498496017057,228898022058993561997784614296674855589970039799657803725740553920645771301538,281816538684202956582497904731738084003,212686865157322237048653658938628543140,212686864563100137711684613937781183141,34401432877147376757435356195066535,3735358751960129278122743826871424333501371842568065264635841628305236777648263853,92605959976039604004189349647271423307244651303140188577075894,303083537579696610674488624275496637112,34401432955729326045929121403638459,1308100608635882037543705861906158101563293629136769726,10421721042099831643834300130269325031262134003228968489664,25962752021862366931282220647486146,2308629783948037364619671061099467362276035,271179956003212031039719917882912281286,271180037271499730046202059476307808967,54778730023964199513533253156406502702455783635996997988340659863766897356,329669314529127012267511177946068423373,329669314608361220001169399044191556302,22068687851210498055109441380160207,1137511577891686624730932940520992638815472457087587024,303082807254490927555939795688977863377,38944762012252443193167342312886994,281815159004980933183323050765439996627,269412849394183482057630422354510742272736904391791319,1644360053834124842595500277642556334314202,1484759985806680731905260841250496298775802666720432860,112497825749077833014115456616538204536096332409141925940466404,40891873363218994328232227413594853,4991683760158820860555331113703,2308629781919647840565619933301245562065640,281811264752620426047860531181550572265,281815158975264327168581900466495165162,27720770215645699071984294274960462477488231876450038612482713955526251370,40891873368057206489992154441356139,303082807343626237014372203119809663976,303082807343626238195071916825347625961,40242836246230291289558373325345770,289792230989302851790598324310127547371,329668097535028352350492895297073058796,281815889340088928575779022456009004013,1860308493751320724673943467985980633136653946507972103406916423415296472357540863]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6500613177717366732344733163773477466105446063684799333861480692998958202721297540217405689873361233519326128687312476000110388993957937688618928401082923896902131172657423245793917011565162542981327294241486504998868938703662468361159458253066901761218034263363453601416971331820285606532502623095748286698428992710784314106629387324502769861194823950760783172289225584465906962481695244208332653392503484110992597647642710219488358030931009932745311485106044359456927976584913891397217928527930161259525704567958598976293134860005209850683156581474758701120658923778624310144484644603313412546762657901287367647426628270048145287838053271850395575304300790071404653082009338338456203671365869169723425863263104319282659236347607277499180373137369674013211027270434557556519845781964966317130974845326294326255803039279178122821483382581994130274038621653248525039906504109825866155260768177691587793007653134008874745096692315827049185200929505865256597018657400133667851342169830607263035927606225601358115072607260122555181541069657064486570793873844983116488868538163399490226658422043196878551153413449210643169229081468372552405796367732540204995414986256000801629989536195696237874844452805984795731072050177314049252805962613185917069952639609833790572800931760117529320451766160280429030079086104867815946047135118621369077297793272693393257181694066949516657346132370008615681359561238100386025885305433306920073119614188429856449544890819053980075042205825606520164202546437545834497345555018493327503716259412171095598315696707120912128381067162236641088173358089539457784599594367499060568722708716179267840916439176114147006645998146007392443756564759992079227205228209271186217641284173962753096210091451858971080169775844177869207800933254027036155112555536005117294083492951940744384633513643787110187893743846458074030286927054790774579739513157209370299411967839131299411202704019884596614338761062388643711040606300354218600870841773520613811995674047501124840980713376736973140399633978619360289983714462864695903415642608365274498643703344664252536057956995928647624809182056823187972145466745395432090714176852990811985086744744071395078760154487516167561193814448032545974516449659808986375877129226089755073860600393595392096497781135526315122328699364281099328234342841540677212037425203817116049831429601471142226932175367430748075657588012627212377498320315955511677547162300014135958730562014442095548328652193983586309592441599357395219192046740565137934679055123939754685177207311065326325429562386279967134805983707339729712851037153216806163580204088760464392338770945602480854199178866326731507305016126499283896944773814167884659587780874547143440865973653502376483963692172335816708472747066546671409827328074451124582933907995970314023743332167306094607380451045311697971682882719908541175264907476197817654898518762091000415250684034120355083074799937665194643832747574468606731548479645840210529950255431530597315315370540383142097119918101316922450255051963690579331311469017503342196120615383575126891775977410777105655409680869136978926590857305015586378518767584726066223741420140258669007615304897118547081561199838408768989923709240358991321736080984530935576824655227562244045154166031523640319555417649931639999832618307468999049266349442)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [27720473652937132327808197189846497139309471368293237234830136605528036355,10544838505994917615988695301111162089145938901406823224324,271180036964461581656105927390750479369,281811021314183953288591506789509633046,34401264523347253393620483181909016,329669314529127012267511116365095769209,4991680133381109799686920508550,25962742190879372838667234101859471,271180036964461581656322212317681587438,2700651024622628283070057119235482987173113,271180767418438420582623331999615292666,229802647553952262425976481571612571864712734855661249236428520542139313296685,3050580465614582504431130121519,281815889647099267244372945263656178992,227087776799718104203166366660779085264356152125745657746911709061240366306609,2308629783948027463517798767140080752792883,271180036964489387983389212711083316532,13732644744760477662855892079464864343780991724931266286950,10691910169163352806344408622477431478374183553507003209065,229802647553952262425976481571612571864712734855661249236428520520147737810287,40242806545342525758679089252144498,281816538377193826396929646011731940723,34888101777375073651259213396514164,265862394705648344612942549387177366904,229802647850514970992720657670889759999867731685279245875791854199320071116196,281815158975260699800538998251927639463,265862475835275876673440246468148991402,229802647553952262425976481571612571924605090214365524541532027371387016713648,126335341539640238421091661979548502802098039377892414888642315096469780454715185341437380,15421794621538115041648685104701409913252558922473140503172478168144817852139283977712,1882543288761976933795005505944996327301337759090959494421068474324619282714203639,288967659384307686652122616,149843630067445868392092162293191776664595524000216372728783019619673260906635827083087954542008636927]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 140954051781978595525088747479742516896012512494968885103832197442650823122200487611818871673150305510634862423290610193409860269301550879998911461012945601210193413009191730144820696854467115966269235954048414825182975058280489839180466527947705212439823387831078873001283484388367941158963097963825950738529072165052124884411964844894077072172967158442071722081343227285102650849237830043690188757862995468996535567101466379951635324394619714922150388568299496499704026664509856904191001188512711169971584875380474929270635106856517800901466259064779594902941398185710676629449134172437133335600711704851637426400822480261460815688787944907254459330656543595296919042535667850424917493762543443936816698467062000615839063115504502836202306401253747161444870362727569755587202634170678619360209460291264144391409940730885033283505248513116945892797773421722354629856197466834483927495480475430675764348844098444660773214658697702454406258676357851028316410824356314011533476681349272537085108954437049197100989071600906254551595834905448210635765244078807134146450005107917395043282215463825372402564171028165096512991681111832279698521237064749572208430666973381314254314263859846945148182218370566357349011636704155240860525122462570472859271338167469614508813828701676936694552692451989635220545606410908819096621891603743846400087060035475101329899571267206263616708053998539773193920875526252484795564515537231203722728510776160589348763638806168115809638756730429941939226832083268842907939674523549748557520551495390680942849481136596552931832697924970590639223585638351803540492985581850880703252211213537716233911944748728768443051113333135658459769029058410597623485124404697259395619799439775819091374665736177592096400236188351966315210194250242162293267141835895825986396120319935798438432047702563837921212663949860668547413648559302719474252389209398918896227901946027924941333430498052394158421749508351355093523877209461725772391813334994803980159212332612226014255477576896790294318772028683239164769012736214778256383286065972966854714746989100700410400270512027667169698486778298431542105738670742462292550784443772191859416490156469876181055434611807929829613880898842603223583001187590079108904953892788297991172613884846635352516079637748907932915340521055160570456420987726031959843403501077672210092060812606271868464577800628847368224638122164437706409670669915390904383458259602132599398437016865533906910144694225981015422660822849873545888419235204603051303495043499768528571202697879394359191949439875376168375531194412087752960199952478188687109762437611589480356198732692591094100456893810686133715196739851287897396042965172138145534952154674424440841435394516691552199939757037760140536365610824771383471535350035824198255826115880891616521150527051216403516830938171472275518676238856565460615240426716143558559775371129777024172075826992976460178260117939692880088677558013352)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [281811183563557262187635827371307963947,271180036974392908297564157524103140908,271180036954558061341822885191557486127,271179956003212031039557772898600752691,3169280052597579674625787074115,40242806545342525866765486751487557,212690516010925636151978058582066206278,25151990551133297450350774944732743,2308629781919687460694900454526919250286157,4753995645838190659735691204174,281815159173344404860799685675424421455,25962762000337853134059480454010448,4753999269073820598275452966482,40891873363221060687869446086891091,30506011848043777960030401059362388,271182714648602611815201425556213864030,303084186587093367470663023254363706976,108675340418637179821649039002226851370403395132484123925681761,133426353767,2482854357028740152473468802026570443396712,4536115777825355249546074101353,32291636405231357677767748917237356,25963197755239945819331059543709296,3169277634155644652601455580785,32453915507237153225034192329905778,30994037522091017821621812698257011,36997502125405991713046903845557878,34400779244806634040597222914266743,4991683760158784763576779052665,40242766921589124632237455900677754,3723877190198438934259764467324,3723877190198438927662693783165,265862475855098636879760462186579236478,265863855375866753692341680591165986431,19473292221276414624823875779171968,27720514096152361386204316565314309870582714216293207156780271993467704961,27720514096152360895733898625366553340855949227728682861292269299485120130,181245115454917079016206844977147822267810532562564,61953459091877877260436888382045494727214634363133890910911477269767919237,1676260544721728072397509576487847205041532556463740551,12163153856342387330883067098790028765519683717097245382282,4009568886768975613044854165418190029391514211367513394646012267079929045919733387,229802647823579707296179388261838337765783325138291057447023210264926483650188,496667228285479297632027532380104182179066701029893256438292999822126024496781,32887310717063413337113088666322112093838343509647,4157626257875680482377309488269809751049528377002620338368101095427765334276839056,87588128273402520507124119655136813270384987553759181552391827,159680250077622319035819605984167354702419477141140,155295745165629610281208551486018505643451679512213,26773830569670458164952863059580566,413067246272208216968549242131530591080436734049276918476830938775,3169280052007283877461758482072,3169281252668782003083959244441,4728297049179121278206568344148675895746467482,54886070793265601186787526811275234064750454082015760704864941135599507099,2221506863867554576318773573476815794345630,38944762041267400859782167568881312,44542112798440445962242664922519201,388070205934956382462777006,25962128096456084878763556424652463,32846388320411448222074965863900325778804552814269335697546615195717561956731800786613,271180036964489387983281088936362645174,329669314529127011234061102679575762626,59744900221403345681862885445059155502640476290777283843357766816702404294,37403150329567397135260700890535630,4753995644657599039016400852687,229802647742675184324240698135490970760457876752902692920319063404680318293712,2221506864029813853147691788967612498319057,303084186547469613035870263197219165908,417060167164010295053183281734908176808117222316833011894856661727619257734892,50910705380221172899503072129708178884722373170845347061779360700033144597,2069755882126168233668337328108549750432748998009747322708357479749572598652443727262720988966,289786876145961771415217476801295685417,1882543288761976948608765322692295985428747839916965597873582385497279274822145835,1379936337113970577778523321002865470621697261439293231,890268388709490750548777219679025226341378310632801290190948931376,39593719909542588444285720059877171,229802647553952256198993438448503784124885431626764173935712589981826803832628,417060166934827709108006053095992486623149854584203826755074038837986570016570,329669071219445976476470443409854175035,1955681867451422189638201157057780797838729146328577645254222741850613887335324141526816397116,229802647553952265841847754317780959659311636690195464699081290245381308028733,229802647553952265840719825622697747532810478599015633029998552171086987138878,229802868733358014958329334164859889721175311185788383848646488922432782735167,229802647553952265841700634745857834328909235375589035017453891289651682219840,229802647553952263430312759233481494154664951539797197364150879642357412927297,229802647742691639771940740119121756885513710182193650060532544864291015366466,229802868733374470405735137004644425185426341985866481625605172470584228190019,229802647553952263430999329213526170355161294234632271870894602704003177649988,228784110543123393506733208485932910470644735634055176305219273640285090359381682543662917,1874199433569333537660362833855688208306944104033854596263511059831517056546136832646306862918,1882543289645427460691884676630978074506911182120157721630218072377814663514298183,4714380351523042100796253968200,229802647553952256198993444435545598262852412538129355729458342376138561820489,1874199433569333537660362833855689413510477298276561252735080315703468948198382169740933338954,229802647688758582401180890881450486958013990030879499328526331263177005995851,36672854840491326939714692990801740,36672854840491326993900825030858573,1882543288761976928861906577325428555171967772559655039139786936349044792710403918,1882543288982859811398785202384475345896329864714280781920287683437919513777280847,1075203251640242302506521782840462013045799608916380902705240538998403980147022323123253715503187127179088,1629755116409128509252846399011340961550713259899061920972523837577661354242106204746779465553,1629755116409232260776704658806169784257802691239776592770439579396395686093102057292411967314,1955681867451437012834874927868795676019281790651505232350444707241115751691883084177367897939,228784110543131535358930998472210903483088075718442590167059197924467764518310828227958612,131250397751704542762158298761808244914037248757639418149306879437083470089428130148933917573081470805,228784110543123393506733208484727535297949915947846568601096360853764872815262903353743190,228784110557966492166764969478079189289005833537889925869942869952193779175544177598666583,238730575286162227439314308204015897762318019916360250366158331926793045102562117950904152,1874199433690861503830138629975948874938060756624913572047149150347854308920333377458972923737,15219942570055712706656748540287904789375721346840390830864452420355115054527707774996866697271130,274537848292823764585041819081847929519836168148985592103100796343434876933478790005528411,246687868492935270649699463921148464869201853239341028615341319745495919564988171217540956,2020866023865453599291902623414187982886726034967437339469553275765260667341885599184961410909,15421794629679967455156095945326897653792870160255788437371688043415479309064113231710,15219942570055227039433692108060623071422528032835941526631131618237782731738412075546537553565535,27720487136205694186497716692472409440863236449529758865486934759360960352,1955681867451437012834874927868790051638020229344978372145033236988255002620793123151791003489,1874199433569333537660362833855689212643221765902776771878193677913035725025051914533789243234,1857903145758753992511810124527115313562361208433347089202127793583227694205771512585596966755,13350953913623580747804745454883904353683922915015397992952937654607121197611231273425950836266852,247185070290298164247165908490916643982151801710296044453263511795110434440714820124153701,70000501414317122040598916878309343475794190448196867913947110373704916881236398864144034260654233446,13350953913624430680282764896277902222466683955415952988205447094443266766909111519814721492752231,273045878583594404658306064643213173986577721202045147536993104710933972296816126862825320,1857903145758628006195370461470973284378353165898570574537636333793708877760717662050034390889,1955681867451437012836420946025235983483030810617831736893363723512750692742127532213812860778,1857903145758694706962120618654805102507657829851739173396451819610208268136485087970717865835,329669071140214186889401145589270845292,329668746621658110020739245842059761518,1857903145758628006195370421042572418155408513314486056521876404808847340835416667985372518255,238730696710380494730819693340345151767358659510821991965425294006859425450537282377619312,11182440457154461119136981285411326733108397118503178573686,303082807343622610384487175481714808708,281815159004974887521045105129060308870,3416556886977941857856784577001795950810913065058916616865691155081045724907181976,1481004571746467187767210688394810408146841,2902234423838251931440130062349815307671453,281811021304280432974074240026029594526,36997413005813602061590875504646047,30506011848043778176238361639622561,417060166934827709107981512214154854904519834298345517430595476270416036894626,50910664909036183433090613465373442821858961343857365172469911369210664880,36997412991305459100454209546622898,212690516010925636151815924593944467379,50910664909036585584518289925901132367515475400783053455785937586839885750,30506011840789780320482649636116407,68035213471184518256568,150108559209487970577409880868353539440722280953433272846142136146117370036457500309002353691115919322,27988456271915671404816280249571214952973336691541346237222257844374177692215553398749,1644360053834293268934271925358578165553118,30830530399284353119635293014464479,890268388709490750548777219682349837793970477842013027832747530208,329668097535028352202810854116779628514,291120891097433159895289885004167583715,68035934126299398019044,941986007757293243203479189113364882135014,40242806535668758018520627474339817,27989360376548988509435489824477857857872954504867085324340303148777554706051694893043,69298373166915582921990721489144742058061682990236041765536905907906319252823003356428915236058175972903260264447]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6048801161673944674100310825680344310437801732597559495331325033626429494907628260464306782922810940494965000664552455941545128142107962365178080105275320052187013181561068881897269503259483260228049155567379452065230207546392219508783237716700227367616093626523744911332508562706156407813478090602937652026520459415443889632190565657276333507611300347213829652354983472120290405940904613525170371405016352350356073959672587542080700203874879560447926777442291443731961230244169658388428997942304525654217919416066596576105956830187766285316787324551661720332478285965186318921344006635526764211683354753345446653244482486896127493269568848489459359089616116418705983290331317896325657280860511308799461243989674268797289682446725471123244095756808252654728228346073788600421050115528498745236477317620046871148556701011814423063816386004272516091147854095900214952726500802514185403206460402392171667954404037193485144439020153643586919800205620541518203658787295607113880212273507095101855242765396566500117591865718792998403620111567979372023899005779508204452566431858960431903858875012229803191800486747314589753464931091271437171704128721382520615956638781382931111478399549030846140070212230440131958197646008389588513123819595315240685562230788541323096680335641081863361925613292944692807649267815512826519019303992129055534568488436716347369909096726394785721005381082146754317047001126940783426979408027770576755439480581602157299289912245478443340398359162095306422558978793941309818011359626052180924956539530084811551852948032456372355689885534269884870055232208498957025720760211397685549284571977042324991624460423141478568900594236950808848671380248416355590585683111103331637271562901111092673383159669242415908780255523060604178562928879484002362411011841828334762868831269557596269488585371057791559850792473026087459577743457346750162943396597013597244000724615189107446888170403445133750113663666844008032391681278412548278493239448047074664029078472081801509068139576528848693718737272237989935930326288247588186133957829002123385066506362260384045805692329402008709556720941330936097566445878035399964069769419918389531294985863927533251558182119207601042901727471834556292086510012902949842237937957983577675208988922188832239495644068362300773698184046603782988161117378592046223652067102671381406279823277653809298117770748294133459336232640967259244375696185740460055526483637431708467949568465949208203923065787677157094643009857111849382688230247507703673940920823006494052106913864981358113127664207575962567429191301734777810241646877382936149983608812958818628533772653312620017254380423935229898847191063139226362328970910977790559937642075728356299144127931423545564842471124203331675046621295440429868975034247198270171864069923623977681475203059457853046600395323187075967299082306091583659752245026315940304994767599854235010343356920220942844599267057413159018056454897911825696325260803558528563981799012597747288827909342589994200964552926104370301123244041417023616973895625283319129529618811501014511838073880076457330612772807680878604548009679574535015197087584615511828403932836694197265815509887091020510511153382759937148918130520556527696564422850855231593180246732571445368871245442002341165824383895417398823828351527504932443197001315572773749751918471973611208020011232079341939911368705597668698519686473781697930644093501106130860913595510989031012078540686055260308312625859508193771067234557030934179457001782498263230438837583941975328874203646794720687869381991813169261324677448266372224049199168255995938147911786843390835610776384835117)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [36997412993723310739679069849524276,15219942570054680626752474710036636346827147738984457367902917681151653662142480672718011438995524,226794817597488770287520803348516633529404729618111006538793600687607237505884814274992197,271177440786321753299694849295800604748,38944762046103104012139896580642893,329669071140206931710863664183571388588,15620440139290579768036126038840363583454147020837594145996244855105776979850159338464143838812367,271180036964486970131641859677476362448,271180036954583449817358817478283368657,2221512845718281976917255872349210439063762,32454083870705731396463146419362009,82526759440256333324529414461531388524573502954276113016914076901692152346407340735001580706107844555052474964196,2020867018694125737162338008442054652034250381396104607644158310889785046530073650521865197811,15219942570054680626752474820451097922142593018043217656802704140774048675488223256515663797426420,15219942570054680626752474820451097922142593018043217656791815105032578644657395269077847214659829,269076156119135080281252798755896440515994354853422686506792636485081837870214150120544507,25962742118342052648240021454494096,3169280052597579674625787304413,890268388709490750548777219679024820683282717285109769046730217950,27941653063626781101666228629323480143902200831885720302514395746383698421,69453588510943375259495464946949217867296720837706425084679076648410826469100429251809773303686601206,568963797382029457683414894474233120289666722331782518384066320964523609479936910330640520012526986041847,568963797382029457683414894479660874472665918992262408306348566645145640011138811769990094262897913993720,69453588547611017783568101044726065771780782657219744666790902757988756077483697661106738463858858489,72155595394727085623287326852457973636659893363144123635970676786422121629863730339189277894468959556263391369722,69453588510943375259495459518422039277259517213623810145858369175705771062315906608057320219693128187,69453655358316969602042758477207754222565708945879763391439159790790976174506301988523157641614170620,568964344695332614979934329345471862330065869075764710955589765267988792057247208972619881365373448198653,568963797382029457683414894478756248775499386215344120485391212812905833388897660234866533106151529224702,591068275460016622355105271551342306421879900225433865009215476835279616727766448443633849970553377175221583275465215]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 946933817314107449879191354775958147911377498193789726128475411464661872242883824976816166458722347376384734983028695362807829037559694672719656982251469952544495453471166583282525663284165781688495908900497048901373235616726390155923144494706795969310362698412030637251689549976101522323958904407998198932414287993690403923509285708647311623420040018519732905205636453916164377704557143525648526741343012500287812965390424003315710134732706216900006231089953361473348736655072414098636344281519531116397732485201678769354497776657388791076785832237711123857020087471293308692348546327233813784653399682043401524322999275698118762703084497123712293718481345400695824131850000792907485102446533935367746488800344723321368108671699956206709008841348969939624405621018300585234968202523095668356775337708998894543591264378189657948531998128600445776933255713558608705183162959124578183227569639900819970352139744074495142792972912710877814276918586144373587411940451349668436490554940739823671553397389254123319050197228888342295599655402046033501225267537104920840538399881481942303091941268471125131219229833034219400995254691139865384896110841515753173185963886331196153225768580581364212641469012452928324549155915992873642717857143799757323771581388225179314833463406149158248693794676136316143621151079736522361770845514178156311681334807980228409749684256231929085825933409043041451624700854329706761298128215916843841145040554064837144125608695345182642238178252367275913439073255780593304368871476704352577341046472097869092104277206826911163664397475522436264164268134065827691705290974375742361510940372782718977162190691041711894352854701544300039607054625836522001486158727540042201414072768035640263613123757877303397346434324390048674695824404041548130586111226199794014016871261973048570288931587195816085380653657096480152156886643778251329546681894727988002615792387756969199649637449797169949741193497008172014485146420849878961892651908241508189486275081138373687222566081910226490715958888221067696574609848627160670163553046534619609558988790880059665075167814524163417938642320680658716686005993585884744402175721159410897282766128218629789218098013408480122798206444065958768161775453041162214118516731323404466667641431541401374120814835260276399394554050876181869618372323455779190342455331680736602793185891914874698094857920825571260741619665892195636053099909037747384112806924946725135462621694815564581607327453299026788476398734099258805936717232485077543102619914863981411341518524673454261969015510931870185923853334126998940566916060156795878037343653675687182970903286558640460942184890903398314684061064184777157266779904669128612940949116939882239351241020677079402791427615204007325894644972990304699212344538828345136155318935293172279667916862244589572045797565579369777218413488133791823000121316573354836852890161279785862982553890877410802755929130287466989386142511267928)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [69453588547611017783619982233084263593059979660521950858274906703087697017986773628679083023749192193,329669314529127012709926804134576003586,8478221253777267435850188879200480979766299121222635408605044212720756265589742177743562048903684,69453588510943375259495464944851086977872389446326259302546860910865689341560631739040365939651615238,18323798731627860196496357503169606224373441504878854844223357141998652299988520992351292610583048,5199501717026612215342449859081,252567355884477956602740941975022901771,291120647708510662520489239448689252884,1860292210488771743545636956624558153705308305597350949035792464764241207787526677,291120647708517916223070978194240379414,30506011848043777960028201499138584,24989711411647997950219589423766043,30506011848044368562083334866082334,2308629783948037376709519607059730924837410,8478221253777267487731379225101250134645697724567169082614053351133515158683975536721053331069476,15543233681095146710991734964582454021992669924643493828386403650788878359814814833192,18824324472458768444223765541558833,281815158995071367797147947480680503859,507522736651480986783087756848777459294504445230636060673667737880498904767031,226794817597496912470961989581885388489704324933073626241602012367678888612907782004546108,3733735970368301969457898134092,903432425168066385196723480517837803970705194149033470833358805582,343626045096456277037905152906234894930,38944762012251705233330202360158803,1955681867451437012836420946025235782615775278244047294148102180867425377466753309364708448879,27720514096152360895733898625366553340857003952642154005286483353323969136,29202639153660701907159405895213062322063159326587565525017707526880083668907941173875,38483182627596004389643719827210962839119044799120152337631675756709431414909389538976266413870725960059037260404,8478221253777267435850188437461754838503066085603593207788395625176144902262462074860908115499638,11330145295695090796410666288185233365271648887,285802113053397515004530094914728827513,18824324433768419273541641257097850,281815159173334733749390673818695244412,4009568886769204772592931261871396983161616389598589931315336387669941447774444158,246687868492935271533244316070342807539926605178691874867114635333206831201956238109973119,8544983082802807953714144853125781380029806530491437520921957259218050992867769521362688460200577,8544983082801533062424091008069816004205256978028067262794523499319011832750399808575704529115779,1034939118681956911002037716382762242034084600161831091182689543213802259086135781650928507524,3723878398533656491556548156037,170161630466852544761167226254355077767,13437678262335750713315057584652286532522173882387904338568,4068854436458481505101722509745631393565642142662174767350712994479822273022007946,285803573664171828623017455461854550670,18323798731626949533375229598187687920010044061698397564215443948866071132780685503461262240258721,204715715834702797636837746145348459170,44461082167422359932136099688848035,4660955911744198164867169649419382139866113564313817411413808215456910662026214557575626041083197758723332774,82525878736787792970186816104261296894424847848087822902583561247924851738588631778344405823576144264271586138794,26043871829302538359198280382487214,47371563053654512605871,10005052861550576072360632763586792032583479489544934529720,2079974648962092179823055130347431806409401,4697654129345215379595180642970088236865811255753349452998013859396063936142069665114358930558462769577958089,253903155390880393044392170314366687968,591068576128544784188575245221981600245790436201391827126621377986924155236313590544518715507633864745277649171782370,1393956766030479229646328592645984961895157,126335341665635603437292847485687198061765968158869161554381129371074556897450778596481866,72151889094240310346082185971346486140296705290841791311406362366867623599175360372171698142433740780448226843544,1034939119228332536938425684470086897616160940706681391029095495690458468586431875823094045593,568963797515528647427318114859625915271700239108162572377355298041743950004730670817779969769845586762749,568963797515528647427318114859625915271700236496790164754838735385888424879405161510591600816451324320766,2562385144524213013866001154147003817938754937937193290417747063527997279230834807969669199313438644406563485416103353343]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 15693386072719063671009438342260028648009280681641046225932188933537120943625103321034976530693964167610866407062318084932466464824847252599205821855931751564972316656647562937523104815970230200244670739594220132214019840797516547172752937849595830084929691747361379230346074257378791317240988938713475033348145983646127869211612902965716573035471429312046758234354574300959668781903984733928556737409523182992095240514615418778212182627580579981459909929080172017364879025637426053552083247809966279010691042070168626942161523251024864428492725793892304929743884975642788267213920924233856347780446607102326633409893030282104142572644605088405928331496690937648662854515811799221105798488865372803844847050443117924348964040110333066869796836653601345388084612090934647710369654937912854228504297680642460393552558131369345334387598465819065654803702766912571223113239789579699555332865978569433507012105583889923698037609758036549778328161584711620792099241602264684439893826219387150734991040408671832553295360389371130742589558870935764255996281671257799761851194230221679196864192124333958135860177361542213975438410584858374276679598598424421579508139530917289200301672033059809709204597770399516937129402523564208673958717782523489330532710873551631139548586328402021516392329448173307897138533500982067571288482725849741459581857413221384773211859902210668525114110611697437349180079174847211871947372369693488648867989395372943382027499644038750276434051710624158331364434946536817603927071544879907753546720503881793342052390646713500403515506951783802246316730834438368537925395763539534776103588801693035168317393945218483686143247217902362402046079525564389374438442499497900153964265478211474328614867506561106256605357646848177031207635710036900222987240314412018314881234375122677044546512995081308776451113085961993951842051720611990953485744874486366098522468440696570148343007806757822264803360833243960759226469884688410866755403550515585823743561527653381977813400532365912462744821425250466410772839567924701110783404733352660286609057802843854978464243162064972170594205459912595064281422413337883809546717998799980950512740974906253875146537485926222003863149834662741461555114998620183999377108527006303596895663722102278147621625064754273100773344546299961707319965262365221168344961614089388427305085189647627591468373263061335906725801034251084147950886586102228445928337189127336653122482562987688490110435184992297773684860485369440056719871232034005103853358118074331853137353966056646570867645879851053994011334050211777591748711137038924198662418790455924103066958621197625379204280318418178834157060457466725743981313174925685460991399449940510019524269119362733543846882233110280057924783471227286127389407068745410078382757828903873598166892111854968382369020303675833136207111282706585217342643319212767582161511726173355897022181148208363166804960658826157099316759702464961301832567886100285632433843126320398311687339226388453586596861188247283038384836745168487614177294180340743458591943444250536539884353998086342055870690426095076192470500187282249501795380652002)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [30506011848043778176200983613021405,1034939118681956910999939383273988236322046248213504467545681255338386228347365045609129155981,1034939117892732830431705803436863004714842177442928677945366631490212026544196726302647098774,34401353679209778997006357381782939,568963797782584064920872974657771579145561817301799354688605680140166191111594507699352430648320066100638,8478221253777267398791292127310590122166643894753073363399415523707169132772513921576297033735584,69453588547611017783531022246208703437212403422078409921987299536453635860810180724025935905842896290,2582562669242502905528003402350626220580356620981070869825920068351872516476717639253898378148071753929138270899684875708,40323817283476066760798954757299645,11419293827321685849271186311693301389683072446,15219942570054680626752474820558937708811195577221885717150782663468597253178385546440078238424523,573444107586028821276811000231572590371132679357350048804931774322793609019377293327245099648648126504438,114098478583,250569781907624042811965614090527251960,3138931044100616409208651655732990229292607255542705495546,282477257954357467898414170734737497599]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 455580276690721908756105227649001898251214583443174890411481226917464540913347253214246950442287957211596747900483170047381382852418955874848248163804174029488230534795485250037975500923514422929777372917076547820517794274918195110945787203055627326277087822640543216389896171015404640211204000612147258312413698813008207285253124701189520107571260767422226260775044497672450369846149484699498605107221632619421985433394457626201310425040589160051370067990740649501623766602345089617217974654953710203391484582251532703921188935886250759277945239921965009590911387684946544276801868790266103337985915149293628239105495327008954260314753980566485273693580256135534856846034184776932323048877177429656835398909201759075869731228479181253630091194480491944555661479009716705006279576359043385191310577973824049980412438801671057240427518885223690897517749012718162475461195624468646225943444250549775885710680977764024393763654625994670619264609415367765029493472857790870123132165199960910348074849892438592532038425664117309035449041199274449668378890033448879339784643580520578731442762824245683817288174332517460802699037194696634264612698386714835217491963963762858694049344198880340175765905083309581157100374944776934756714004576868257027678645946498476166604134304224084285809788870544235638687412304214583176508588880033249255842167730069114142491916337632049512354516896380291588979011571271495207141647207376178911682674731029240247890703244886678551836450133424067229902344755015972700870287651533653391945210979132303099825211339096334414082509122371114611375507956982765599183075973393083897388378112084698780146024624066045951154871648781401960781872694732688363333991655795079452321755606429323212891255794092487046742660968566065535065331336320008575195635548407019348668174539698978947612022118664400555696939824526451410419683643956674180252852064817309305733418818780201402807457342374956836303615035820037077044748849249004352951268046338745707286059754625512260720603849860228984370678049259802908664749812975021598554684342832557177411769060381414909012830831837512116201326545741479336680091390903866819999348185778604545614885045806714495279885821369313135942583846740908024485315664510217575122600177511147680632988338564036652966708133449537892284886692852858831861050107721434694121679794232196246790273212643445824941574582599907076490290575461381472859547836743951350017498840126770773405654186518500634436252033738482779579071365161528677381440038714907548946215421488236453498868116603155649201040628107624881437029853171239069289674246364732760136543751468279480699051150412008911573642443198373564311983013040364823741194898325998400589422841418742683604880118489279607278571409586617149491579975481708464433749631587481305131290166001487663025187994237339287749133865)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [253903155390880393487114028083395927704,160190229651550864540050922650249862811,25962742190887637160160638316093092,10029402183638164096094561344207523929695376089013842878123,160190229651542401468567449924583038640,1034939117892732830431705803436863005033613224026082017042702839666159995553310394941196836540,126335341643391761948108078667255416627976307161423957966537945922673211613120304260587202,33103031854804450847416890883317464,1034939117892732830431705803436863004714842177442973279435763692736495097980742023025659060216,151845242107251372618336412797990309768233617558004825320653326695605933679485157183895413720248589429072026046101002815724817945383276158975]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 59334122107609550904678618839978974693476351384666999404278303081633893857044074479058134000577029555632650012269367136090467348490377810170064490126059754609295125560790078241951713711222954083627615381635196279560057224202396907635158241283099214231826159157339294967283059795437545876319639436041968793784798616006821119074765178875661528066929275592696057982913555991519715376397221267050970494787613194333473375339920574476832689935439861678205897760603333036451074650929700258965644119067685532510050053431659549419366761329647470009071090898876284210888322689714345323855550478425255623783450168313918634745921326013187634701963767425104785238086357974495007758589618720291597558843932178243946652834548940129789590797202361960749555555327295966120189127882261981958454177980353318325359022803891528407241482978114541693546979754689180569306088870385362922163202632795162724529103963312217146813226156611636772228470575273716304077360627487522651883404807508985309157767089473235961012328398413864767771721035432826110295531191866041887581214591045141728106358245229412977912176767628057673094165130288209437715928273555663171821346521476480556752140510245098508097610944279953337745925684748183557474233058678412102523502604284838794347615220897226977815538857020180422203017982002258238533667733200236918734527982488126289260354290683666292562062351262709154478535846826794737303818537311411720033414143195563635719022738334941032972452123604881811315149898820051625239162441158528112478768068214307641621505797837945538062422055072374069341543331228195344577338197481821019919258297596128663553853575883774539714080291431312188477428899694752650403688430375878052307179789427091167956354585037548088970460743391859871008426450317253239932073563663387341033882278791976538875132387177741803427510869767277829610402289476339881197051823233736714678173917924388213062816240123030031550109729960827398923832725545669253898405074376585201094065332762990488241210693494543102735610949325332213669519238473575822285200158877106362243520777250494629026219618293212967365141965053713503960613415591340515016816663871102514919341525443074327458789835124445833401835471502947415012532783286566384899559901064525064873865203359602293572073359982426744871497980348583188099086306955679117722251007645495253121416245073293108069955818632083338426602270237937620682610452894927451175266085084960490123627662226033599030718066515706002548717737096092074596155807091936877883717727118068035932238191602795355429324136697049537131138728630493961835633042949394939055618145920166915574474266309871531346274447713883257188857682587619901543220660909796083552347192479705417301555923816294796250169375263464989170717431084674887781077913638919931926402405861641288525741448737434646459819914311809864942862620993645127299214178288280042981603738827423596745508831655533)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [126335341539640238089807837333601441005229757988595189847188888601723393829384507380310042,18418567331989838239479334831398941,30506011848043777960023798083985440,154929522082976036205090729937225467561592650735653,33103031852386599208192030580416554,281815158995067740428888890052562919467,122688938030,30113265196891512530480891591937059484550556020337847864073051205213779034371024756783,47375868976515513851955,253903155390880393487114028084201234488,44541984052677983956524303715147833,281815159173340778526134768148231233594,18912295172821465680104449812030700557232775229,34400759436557670040780546606637120,36997581370494353021875997641023555,3723877189608053087095567917124,34888131550802225155689387042218058,281815159173333524528423154010167713867,149449738616305998608393812155153373564827949342800,2060145019929749903983484870737,817866188187384616150005081525972856204740145855169564412882722898,3675933883397215845534296120699910905331312715688372827027235704116302546140930131,496667228285482593461956307569159318743310780053263276407514784523666790293588,2204299731531939924061931444926874987320517650268896292774947809827761322826182491096158052437,25962742186043669560208717403037801,3763488853012987520906568310891,271180767438244250514482370692709621868,46935259001764478396531608675673184510403307616445401976802592896735518833,1860294019740166079902601348108546743334617568656561908828789365836808011108851844,32846269749311296093368730840374956095248840760067191491522748651701973520187109679250,4753995642296361760984998617236,11182308758318382635477956211603936689588514925269689835669,364888988044835015278616128166884974742,212690516010925636151960039780141015191,271177440786321753299694869087009906840,54886070804787950326011865633098519814613155527330244123302239525735243929,12187155905177335608663113958435159260230560773048354742426,1306833841974327220991909158584722452652188,4040897443360881755720910545056,1644403253825741499600943934173685129617577,124843250524779997379143496938512456969098380828422850416567487359968048279690286556520621,25962742118342347886217193354469551,212690516020836410021160787351937491120,1366723537822285269787755305976555988525237,25151990531791813673047909928739013,1640340853516347009677334179357797660526582215253172424,200728275761249002707384825279825780938,281815158975264327168581900465689862347,1751975781440825385578492479395025285401816406907022686796297672323141516094401626566185918669,27586176753566502289896292148355280,271180767448148981820602349378037620945,281811183622982011441178835392545431769,40891873363218994328232226607898842,40242836246230291163457577316524252,175401428183101427229613827673078337083423846736095,281811021314183953288357282199721189608,25963197755239946611986586878255340,2700651024622568840187506703956555796488466,271180767448148981525418415401665831190,6179773384982114630811349126402593124684845224773207466288,40891873368057206435948964282638652,3683341861132885107272108149509599275973586556809678892663549208338469614620254528,55769494365153532106895347129445279921818440724069224557485855565243752769,2177973983284185192088931761632634967269698,2177973983284185192088931905767614252425539,303083537579707492335030861186820481349,40891873363220765341770686139244870,204715715884220399208252957143729348935,30173936526400594798797795341700895546095580280615184274908554535468489860410860904777,238730575271331791330524479384415786907551705355112419824075367823279194545583126037668170,289791501119667565757524826864502841675,35374374528327423139978554136731981,279022620847330813124468283505501459877182145929717719378296464600635190100389232072204625,8808056124937074326219056810935641108768718895693889130353527190497566161505133280029105169702557388944548184,2308641082385991635302718449500093135724893,187093619676818545839800549486688065811837476675935,60517895812239670270341548313070517046965550735721979390535850459560943968,394444524411281531054879042373160120526923940038407842357700460464748459467105,50423591150891434667769152456517549269201220137499496228856162,1366723537741115987068746001746240842768740,14352890428944311065960315595206179961182755946982901753874053528995909085174118308034940287328619,448722066564838942641173083657334421288865350542011549419275853486292729078125,15239602722981484590591603422091010983768510912261693976392283696923337162951382802798,4398207114772213716999163979071387989825006253487989498588055819498563098504048141347645044255167188245579292468547002737,4157782760992740343187025001712375052942731757151834256412672244476431776882106742,9101552230019688420686036732126985738610191182222114750027855860139200800373853818124269298457378310738682236,2308629783948027461099356543830505127420291,281811183622982011441178769421579329924,229802647688755290989056689136881430535826495401647389101629232006984176509317,6794319631787484775507530353026917106319661053235475980123600430834054,238730575271331791330524481029920344228757747510081602381425872806015060179162989386277255,53008795813270055963066038795438501415807499178446895737492572550754214280,229802647553952265840719825621966907391382181161870400256093605550343010394505,34400779243598298606864944455754122,146526735341644192771986442489720807525516084257163,80353057388577591470952611960234971351777968298862099328147852,1197353860565686098798403322093259028636311774009237901,54642048680420958744412476613425095627953155775754317404053902,54642048680420958744412476613425095627953155775754317404840335,40242806535669791468534312994349456,80353057388577591604778867205888004411200462250041044715970961,54642048680420958744412476613425095629161343293187857343324562,80353057388565899457853964736889381498078418037462021700067731,9808722825754100532248214942483729077105289479851677852052,9808722825754055930757817881237447214594563797757840597397,54642048680420958744412476613425095627952417473612810587218326,9808722825754055919866122953539781014063930646841998713239,9808722825752673273663812594442763736821797917120327590296,198944716358536194976817097171157337543040699979121655453474887904334604858589896478564761,4991680133380983646120796529050,80353057388577592987425069514786589657932500868440089061499291,1197353860565686098798403252777079309392318783881224604,447627662790008494034227008417178383394089724258119186529346757021,329669314529125802308349581039601459614,507522736557089902633948912142310760626169777935997803335735808667959874298271,33103031852387927499872723498967456,35537188440980157873470171854348705,54777975175075596672316073593724720841718355146252856583157018121717948834,14274121330313343125339654678985121838117855651,4068832725441655118884069847152965326273986358619003956908715747934201765721285028,2053457107395679342453341058223806259296096460778820508081579283917236330221358912464508690855,15219930338389377571198833022834675366281898601171243354840880694360650439425846125075120859128232,16555627062224972958273029939863396687224678659490186451725492784095047590283125030040751792464297,1752061821214441667093107298264979799037771274187102062111415066689303423114986460214328697258,11196199245103922525877784961514092237309878700,669741501215052879916647627000404743659949,816250613611384251868499331461472653642922491604847134989957472686,204632709733331668595484455248590324832108215869871,210883388191355692707493741390905716874741005687860705247240396323645306294341871920947632,2308641084900911383697794528023898035069361,413071665842306335634669079155936090377401727174676780152297628082,30174455292148818361225158943003023389279725701683259960719159493941075799447733543355,290412569452829584535454631001914293281973074145157740496335371811305205015002,159655998482847466972896135130258507350735168134063343677376935756247679180256079402607098,3044757576258936480593954827415931041544567131781774367662567139424216491603122240008504875873995188898329905952390651506186673988095]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6127456468630733539347264848816825127695879743997413765531437832345041960304683776536207976127820834057684121766327283330329704746281695126199643697830281039709130038358688458031438093130119086392824845035806229143204980760770899863922786820824285420619739724059180148737668694433586259237220176496750004180516442494313345862788134142981564536200267493401996670420973754342618105747187652118982309363994921241405174613635034813527326081823908541307855124026259598172726576723852985352825843439592115841575949732856121087995644388227447401402138557664471119453182830755839059095803759318662033642107279706645574991192428114705517667213062609410010769619569323964454672090671078825772136166540176060099157033268051592740462644412028792787132933169251546443075139837873286618512829627848388721949409425776971477940822193259009671616092852601375186823722424203766714779795362244189830168020919334110557481991035326433674459183332286596715196784978673897860044459482954154223555382937601102982275870094639836009672563507499269085720050380452238668462266351381996636281586329179328984791163754927295571020114021240956291945753819246715804287672072762116552305570520476261579728207552961579828099655024256699710192734542916395185132463513312340203697224609204629752855320051048240369819441557283290478275051917713671836160659058611951431751044439417717234335456919407302343741662888960958702078221687228159318742998154937230888582969415246298963903905907598849482914863225176947207470045021809836225362601956747838521671818572831879818583954047905356236129959238539233330219597623193035269691697037639998970713707029369138130762210677454565021760856467861230715390934286776174289067194438974416796706522222853331034909765263507935934744637990140620091937982724473105203492654669155568198259772703657445691968221974106228454593179643074701953631538556196051315149491580794628510971775042444145564073974391152180522834917775122251740271365926570372320751869851924150100459250708036326913922514195226858263792261349118202970139605430132242719693926390168195429061132711287071332057039775523868223870418646898214512764677417953834596462686227965777134169098175595029791115157827611673027876517346777302335203223411852293580299625623433918362232832852032124206663934317775922858928496205069163613890596022281334021927787052649217183819682304566262877786780566537269849158466863853905922902255822952840877395569922248860873494565037373196042636208350807671764479766586598027531994608261570189003545496645869130575187248421202123042727518590583369791088598737117095424102354670566751282823172144617286165530122306013541048456512868319677354104516887655871087597061716365787386963964423852698773286400661553593076954592657721120324298024651800417973975404488244581261450716885950725643090865313608232034945007581307862368881574909881629679700720658572412019089961275815109047626140239554895406721502366838882677807377028672186228846826717532377619122998628390843382448352233725137370334481483700863175353600732688064145668743992950650589139519124869690825589944341596239067342429879856629279429742747686602343927283125983389403618523717521963209586478186407387736000200964096198270774339597564551913836324207284801365343406304694178770643912094744833601701938177622622880837436844034635267194796706393969588894921040174646535183536266649947146072230987768721835941899143482713457937836657814804827371185826969086269200542142816534190266775922414952147088962704981414296669928448225218094293435937576635713811864975135731218877946356384820775862343410304043289507949597068954335264398678415437781928868)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1377623211525610452173206281484848818561673,16554942615650186912803272059110078331597328297129077773846450131017864673892992243797285745730193,44174560463046645918969570520624851491476120324196181376366135874616304302,19489279868428106719543634407071194170140314470607827830153278420452516441708241724081,51629039895344837329657718067222351420174041878117539623740082,659897750856239223244250005769650904151542993178533770460403081909,6686479843511944172066948835369135494358813984761816434459415458095798,24978190467495476760430668757238696766329660089,3383855108984323973637878015082421706623583960241792014005753162769105,8478221253777267139393489979677315574820528162272817676796254708715417485697055216163420610077395,281811183622982011441178789212788630228,80353057388577226184768044082529349255620171277329880649835221,699389860060257781480222709714569349535562119770184411221917442775,50423198688345439526033692316483324461548848662811209264014040,53008795786941380517719930961168331460305920465962016874932104054676136665,5729646919015638184003743901064576064728449720094987957497506206065371,9808722825754100673805679581594135922498224244613127348956,435152680783767283105515888361393780965093459152799402452236755653060748387042,32534718329481388133791710879949541,1034939117892732805101744382284831373619128148673616617439375593932935885858331813915765351391,13470646561674775083558741021876126362005611488,124842096961362860641775152457358829603094025222937953120580065694656410925691053806986209,1034939117892732806006811979950351462173226232641252413312167158019816288220449877220929938404,51629039919290080155687231479071523719397622872160338407859173,413070862324244337139809766060199469297811910467116079598544364518,50423198784140295095706389541602948664353977327669135759647719,50423198784123487648405788355349800971507025967129300990960616,4714342874379803979978128139241,69453588510943372405911469913516569190576075001440394023044685410715690738450245575908414744946648042,6155175632096823357162672686852688452034290230238322631659,413071665842318312640587005905350769574605837114022860519487316972,455959072142156392702463615869134549149030964456476104319407747460925949748205,8478221253777267139393489979677315574820528162272817676796251385402029204643238628516203700790254,69453588510943372405911469913516569190576075001440394023044685409386057015241466639859069122114593775,69453588510943372405911469913516569190576075001467337172308568293077528020990096649972351104580690928,69453588510943372405911469913516569190576075001467337172308568293078258237257057196995546225573995505,69453588510943372405911469913516569190576075001467337172308568293078095997786059686378624416774988786,6848239523514676335419432889062588022684973456094417341457132076409843,3231289545965110037370211188488148594119611349180498396671112295192522644134306804,69453588510943372405911469913516569190576075001440394023044685408721524216315693025542878799312561141,455959072142179431172557676620293328158459024719314744869756524008488085758966,6155175620404810258515449341223209790304026072990862287863,1034939117892732805101744382284828561379459007472652214438371386751406635270375901150994080760,8478221253777267139393489979677315575021493530449266848516196949387867181203313358615306465027065,8478221253777267139393489979677315574820577235062874314280360549316071102872319230051340714615802,8478221253777267139393489979677315575021493530449266848516196949063427855707400896169743988401147,8478221253777267139393489979677315575021493530449266848516196949387956315304731559102494009304060,1034939117892732805101744382284828561379459007472652214438371386731602013231462924147415426045,6155229511085434379564203724795888954165951356019485713406,8478221253777267139393489979677315575021493530449266848516196948982278413879681121111580579308543]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 59196544621814493345124943589458739452883562964892243731584942138952987943053944124973000111847336019943129172322805053911290612860672875481032218360127257302213951797562855017174990578830442155162289193889086307030432967957398174429564392495255014024697001930126649599405457302541466102205615407919652268542604304549811890368025852690206609342918791068368321451221619165496389969606485617672052366425192306618956743107251348036113831667911116760634052946227071430527743354788496296437139409254333054343615820692028405830395126405637921060431517052344824673315377181900802275895856151571904614753499334020631969108023796068018109460994416518653112450220253436976361262426993086900207142636051831969268717609017480008033666121930600565301178075043716297791286946623884706843877410003378054691766091261651973163474069641042254086333231162145884349821561366973456919534933183875050240258434817032334408554120192278224315395782403485513779167853653477570519596577893059189641060800537967904010377474899196167516375703368438531077073364308746006186263369521259751206809289532249071127668763258647490762701940880928055151142386591923822573801133619088898854803563030988743979879308380981370692861101414017056655282874284384000835363103650828596739954743111113163902504570146652557109640287053134091638508798933134932893270522303414750480888328015596765328456718098009385649473929011560989513274499913559780310117868410282338918353001798448018587509054506736376549397814850246643739240507695441918683420039889983151101153850051173066416836061953988701304810196597562327163158610677563615344237329745775115086884253628161159237104029820371218659201902570710870357518262276942602405243576451660696608211326853200226043614833333016454239116000010271335095462688262616281988047667300336516949436687137628870706856591047240030452994008507104798609087843453855205337941017447456289346270854833993852469739459394286123710672108562631085684029612066023080145793145994826222353146135622936811932009427895554724699328386388730243866765215886610370831065437525875038020369391020105922371969110142502714962041196044352272211906651211316301737340469802136301490967631306147182470097659850105202223856237791182897338943002707902939423349031465439728312329910531536284757220789951723504036577418854099122395212417256535172783608327413050765207702462859882850418026753537126461834517436995683622279603657465531132161567501896437515372904789863213817330707230345790239611490598971119226841797510927339362841444564510292525933458986888216140430969912264417405730442285795128975465127995112563563704287268065332008817954946976879486684229024609203444470892526968995157959876253506825200469543091464629138020344828417084836756934200521374772127318458244143284918107193976829869030886019940795012360013701199165845984487924240845805132909311266484710040798455187112108480628731780076045221630276520594001944830974830075811152120490387227755979465464516200111357098887221840334302553308139480)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8478221253777267139393489979677315574820528189215966940679138400835539569806433047349308661277696,8478221253777267139393489979677315575021493530449266848516196948982278412670755301496951404602370,8478221253777267139393489979677315574820528189215966940679138400348672607635964409794781893469187,6686479845119102895696246741317093054565346071480410628260543990080517,455959624308852057598483274812459664087064346344531847506281197966377696371718,6155205565842608350050791875623589730584957313220701594632,8478221253777267139393489979677315574820528189215966940679138399618486048818065928678028582429705,54775642878049846657677207855227862913694681058493733887368571963649041419,816220684022433161710283615445367085040148358905203929583367496716,8478221253777267139393489979677315574820577235062874314280360549316071100453729486852161882137613,8478221253777267139393489979677315574820528189215966940679138400267602393970758899074212028326926,8478221253777267139393489979677315574820528189215966940679138400267523156134181476437201791329295,6794319631787313064171224895386240735905103320936167699213519515034640,8478221253777267139393489979677315574820528162272817676796251385402009391556800282646158004823057,8478221253777267139393489979677315575021493530449266848516196948982278410252165648389556597269522,1034939117892732805101744382284828561379459007472652268901495240051173349080326802490863494163,676472365726256704821988847292534050975202644525235692731926183826691460100395438246510454600509761365013,8808056124937074318069916923525170683690744344336190286397759040206080760301748970706579263775045847659684886,3735221242338116050910261315359918568109393112249385460119503838361557603246679063,40891873363220322493805533695616025,54775710294373367912785552787646593973796543311651375246808568734269318424,24345952098992429396842289174129991436746331568238176633282809444799777154721262970213,5877681440283082879365699058299345723505312211008600146145190773794151,200727545574647876094908289217842423145,4660951427059959954945060549454589975524660584623200987038050097971923342935102679937038629439987369933645184,16575276530089513113164441546835915810176704212029618548275559805844160013900428977635,1034939117892732805101744382284828561379459004183693564062042243106070186279960165438439138789,6155175627346943035837238202680795922190557225187429066217,33999951886831633572201980812603896105277552433298840002443284117222269499097474147826,1022708447721854411794484869235746699723143550094305297301712896028860513872439052152587167221,137810947598158635745886454503319146619002518319297817336110483280803478048280049693767750186016450044,40891873363220765341790477348546045,568963797081648124155965128101198603799070153586321135699068407788125688227408050522243767987015849715198,69453588510943374530735226225785572937566020427452225598827561896963269581755078412455062875343529471]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2779308434230580517112608690145850464876351220042274247711008756230822677926631456044671632463410680269785970705063673205919038406775233632655323524097388305757696606115307261201651121539605515997539790797729752601737886058517877136576038668671077718347398527810996500092853167469115948238586561840770842914452012901397008452454499936288901882033702632840317930875660340998065644225587667609374931382602198442912761892900396103785389818817870791365890555149870095948661796867012438357267667475584463500054761958045419107621417670386065646444475268796495286729015609114244032325424235577683275156025711085286054162112236683949578288740502218899752893758493402065882780732290168104678477118441586662701864096646557292533197728995534562629241553469870688529000463694367910578620664831902255418124556825877721392747335336542977303131352356605231375992698917410759573471071446375678724906412061605332717377133617377719003785575415910980808694395744982285082397812430578761263672914296009766337785232481427634303642414620364738455236218101021181421796905414758770525135789675736817209915676098707303881644131199338520264358432259451519458452326491023472451895478618557184828850926339460437374042535521223784601718271011335843984190729216489751943886528359721018090089706898804896157085827331379273691102102391232608527512878239908433834828080137714049429106032880428480948417584181968380604219674629478284323090831426103979997432443513475341606865219190356658358764539010188124769558005665749013286141553526468666789361201268973355347901634576369341143505806860444142832965313877223020831400181667452339288101643965525555569303256231769816354648238760015538906779453209882382360815578731168639860630690787206978680708401452136984696016142526177734635393283470358026920350439662991182096880112593406334293984975611053982930405589290698362682138249221320347784898814696900131283545663233808756640622609184286620221830819494452859440966853382497540218026531919469983878853044137187278228057398778568173046569596069338413160892004712654610935805313435204391487260544573998649578263376915362066225221360354084812152521865561390845068966793798673797300089442374273067404405664487770581885099998126651138221163082579253708069663219211238913756849676635265699721214157958707121631913265378553113879836433042356991743397392256373557902145975564027054004797806929947642085866211808170660749855319033166297618344977072013509784175882251353174506180189330459969116673556650491561936968401713716438630021781870581494732564577681517160384844186080000898012206009750553615394389232692580735551082724365761874021688796863440787603803258314148103001504223913926182625161212323013502078424070153016404436141774194237079643668018568091942936508312187079329994832328751473919775051599667292725724837794542709049335080281286371585073290304288874284159893816008746508272526501333078402581637866279631610022382928364027911646755617821069169356722771983511330799532573403184422825150898596997092838805457241966236522037807736133143162)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [568963797081648106749226761531529170412879258849793453960925254637826656987362755261449630336088925120000,69453588510943374530750051232704656953809072192050050226320096913175253834212340054115967362383586817,8478221253777267398771389920139840446480006408635353623302139800083940612672382347355416994883074,69453588510943374470041648350650623487575887628335013047599104926529446229498149187675034404658456068,69453588510943372405911469913516744435165925152562677485419934359627543976985026764089306112306816518,69453588510943374530987193431462680522036545569347843061603593841770485709365149186164173451886175753,676028851320972059906488846561466125782782887612137625719640746505482001819418585743596081861769377364901103732368906,1034939117892732836764085683602592442162071752073285090833470591742856073828343375499578418699,568963797081648124155965128101198603799070154590657419348709716612421178816743926561541040816593811121677,69453588510943374530809338592087390273114017252421850300362875180476256179856516386872547728800458254,69453588510943374530942729269195551102993894433704150174259046836326641904798732163404264584792614415,69453588510943374470041648350650556084416603699048855305475907050245719964069098901982889126100313616,15239513789228864824435443415204935254283938625846918105539557590067383977372995036765,69453588510943372466649528235396268403136081397423793055033672946204665787664882331179675385346500193,69453588510943372466649528235396268403137286699048678554279662036245925658833510810962629437522290280,126335341702689976618931150477468206446093788096189069691948281407944651398218479535498974,211377797268793526011978386624345420889281339813395248549549731011138909162651305333860065,8478221253777267139393489979677315574820528189215966940679138399618486048817328022870889750177508,8478221260739914251326720143159608530593433805843680337765283346129963876600296015664226385372978,573444107586085864751475633498211642238781941010383906317715098964529528958116755411569628531764160997171,949721224271956966653902350971082982061073855818669670391454315093810260388672772618401867165170715961140,1034939118742665313881993416740221420910281214046124342654796102663243496269735758274949654326,69453588567983864284600751261974843270973154510273256978513420752198243122915298013400407056607979320,70000501414317121494171397985808912410406277711114041060223643302644898258272819649326939151857198906,4660951427059959954945060913838408801349054398660553004931697125340539285805869258221494046005012064804906811,568963797081648124155904419698316439337662372757048579439010958355724377362852003234631415741961128224574,3383873209534871375624473524621409244170482300532374673777485543647044,126335341702677311637977936587956329174262937574815058425519525556518708803753043747252037,4697654129344748103903118615708444422099800653673032072350483406626848301085202398764826008743394233647474589,126335341539640237979379895784952420448179300817817621908296424842815619635222595797886878,371894615992552173485608523386636856797414443074190923090454946675458031988686508379142464497324070815004454740404127,35536035486627599175277771451666882130499876208841915910255936575916775878404026524467971197277009030779397394053918374340512,3105686584486022177638542777626687669627298563490024707883641015255522612661658348175442901917795241473081235932463372613384416798629,126335341539640237979379895784952420406273664192162782607646557144517327832534849475946464,8478221260740217808178798779211694846878970521096194679037737729468874022418547289938373212481506,1034939117892732829527190588154809677366530756295960793035459613753740115371792579853704865784,3557478589911028452404415257527579110386544101269245983248487551086513802018072575]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 31785776661934658075355501399382358574031091829400025472131879720750946817610466786270881295984381257283763000592587014482145404962000891314466861264995368782366810812902071698129463521476101751799279219506517077054284089153979550181432269674276562392327117254534903722476714698069197180581886717776044427277238798058779819216193703578682715607805154300787655827095219975345438631135218915615219503732347023591819629387065541682468324756849793285116348917076687243335372022715369183063414955181037010911725581380636305333540290570279073494598282222183088818641818136801725955725968751869462760119633767191329457151124966626292269676087106045358705426343410803068275272403679556758699574126449129757923836984803788114249274079951905399530912083326415620180119206907258475924365704522247056791543602555217925110044352769862584041623110210639682587150475158686502786426717275227384850143287901692666149959598470643541134353165747214611899620096717089901397462138331941104156207177335669153953410832554106422783238918803687453486891024401527255508699084685287787901227362493723408245390445143947953299702851788881229169449175137748698772743584322170598118993185082073136674683729049041998983654142762289892965200775318152682198243236564707733251666868553993241722224623559527218096338546085425034204067035957640736246918675453006640978714459107397994052785656061290111537889588435901261857184883867517569934036964504726243349323579564033394339707873220949377735366717808483856096118388340132072763473463178500349181548494151636407327350220050037312369415807167501424007040149004888084242350851720464495024097942656285923528927466241079679211676274821973308993094558012333838922198590217636568167243507942496604927342089318404862278262534719250678883498184938008860367712873980196735185602487477110946926663319324668700528459906549578304610368057345703657667649278666006241621764746008593976481249084271870019746450222118637077314271041641151316824816645500044652543855320875321801690352325273553044028200110498234861909610387759345656730328845931845582987487776348231893464015974029004232836904480032608133148455116478694828029228662605973847809506789274248563248236913693665449046821699018937718916286981506564531682041009381845111001387067430371176070737129906997440510662481668287222645900805048433722429074964049754487253021529670614684542064502004276404376670951498224016964581543333604717872814343706754859201139424513498409970181651057530038565894023749811062720297262496072930172512962751610129278244321883669421096935189536102020719692655999149061112351575045906894785757793971809493032004477076718116667892343819117379064561725215018432434193195983483018000014899625505442394258184128566225793311680344493221900578026115480080379375317858833022261284894723107440140391895032444910351735069370191260474754453078319339937489211051903258026525219151257245001954353361088615756870124503632077399095153479092928984267576334937286586419351275900775702522814914431973492298)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1075202163688607704842519155703753094937661522498115093675873461829395794436684028419462367808677734361364,126335341539640234997771531040628829805451622885711157581809066628631792848835700521543957,126335341539640234997771531040628829805451622885711157581809066628631792848835700521543958,1034939117892732837668711380769125219031319715722930479605810595962377024170672612968715364632,126335341539640235770821064811972008427151788263514637823291686058456848931707638541035859,69453588510943372466649528236058863027186795059961790779959165359158858819428120179152491580485642581,126335341643391761948108078666251031244601135288063077192014492034302280444565367476562263,3723877189607836872532012280152,15421794621538114623751407597732987503425536896034175027415636717527048187437905979744,14552446621329092669157372587449509037056599180577069924517214297571467773191683435834827096566115,5651749553596617852719293418378105308206251671342174960537608896355396111628926802896236315009372490995706213,30994037522091017407257661631080806,8478221253777267398780436839854417756944103050763470565651968549362095056713015602918418001537383,829384720677174220668779981517817742363508429421666315464644766056,126335341702677311638207096134627109612517607203054725286245441284110303669842424434370925,15421794621538115216876819105467013011294831388124231649700707711775203948565631183214,126335341702682739613353818215254233259530745101948240317906678872692185299217984964897135,1021393056021610034744166594389981222665208652986855493391221059068432088504371233644784934334069100095857,126335341539640238973231369722793605796878508360054447761093096316362086253579186036910451,126335341702677311638207096134627109612517607203054725286245441284110303669842424434370932,126335341584109830982947701035964051313993566711639568676780340662474502750364816570952053,126335341584108021731553367970410558017352805963079361333269940028661386225614692928301430,1034939118014164479296903303379228609769071787452377997561733975455203790799283670297337768311,14151949052094225585554960433213820557178772361445081753304028287744010169481409877254367585872248,126335341643391761948108078666251031244601135332724465927826365666449060837587850277005689,126335341584106212258602186609382686920152926467232409828344945548929099299082880015247738,15421794621538114623751407597732969543031737270708286551308140122697353791760691734907,4660951427059959954949039560289867055617761433226450855041717715396018680362021451843514281946485843973745021,9247959863779554453267680491325146587259458181003972323745554299699628573619745338968113587060864650242533760,14151949052094225585554960322785879006320162857898772260991550527791661553140262841954432717007233,126335341539640238973231369722793605796878508360054447760606249137052991685846553409464708,16821932846996395231397732153210862016413502295377471360737225708228085442597551141252651070630278,8478221253777267154218497450860632550806302432505994940230606415806117304308968876215107634440583,169715026434899600961660220110745716459035247301291048643173522538642708937456134368709536950727363532566535029765195998710006307394924161417,126335341539640234997771531040628707187847959814977163025246199204822392450969194001967500,7486548446388675062025854439026724879541887890949829025049056933857087676899323358255404987243023727371331983,1034939117892732813243817557272740246528524090581326569779519871386069625615194405739767638416,1034939117892732813243817557272740246871815065452824916806673286683458961704270182088544725463,69453588567981377546675794378691077935615459574031275396582867980882231590922531882102357752295827934,1034939117892732813244038467098768344947501851179645838415907563171386341918640867604500163041,4660951429247210679715140855438269551704816097704782754268601646431842266656280352441729050013066476459764223]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 275886591516191796836830447080325555277885812941478986568014975664293821054284470880908520478328554816468949747199202772333851480989278323436430899218845382648234055362278007106295493342768375005801635891628948801098324403734854397797779208689013521192312303178249162029945101171364619861623581675584708905214034610757317893245972869739951567489262413411980773079128419008901968583519578287434321066021285681994251794731890844562860349134464711082741324416779849652794870614392102302417453392562740735517179838543488582444960489930255391806734133450051408503677215631443719474864991117770212239657211234192099342914915110416394000226861722404303103495228054372634138223639335532097943969403270390503791939184778979402316415279664039272013323804489909978350339232015335949957511067468776065380273131486615509516911404204144802643449332835606661776299246747701484286465291628718936349405933816460489788625297010425203406367231193019152654674545423308791578414655570763823033481923512074341802680845117638876809023122495309008262099109513591465932581200534274666672101359523260221695608954602644140298534060123772049792053210429230491692794550753750685344951055086196065867138071485238838851572173095911256122811790006818328335639165273282072443033503106606188983914574716928187451256040798395610003573750308074186968333822850168407505577442271455888384552375985925425850471712448162774243264633509871714608316915109658356382685490708006046389703209368663229159107777473340671594744825691359322544152558857161072218954215740722310804929370173026911175166950674545189885394292921132471303882517757693638921889039683335427693489957450009620861242096170221904042898540208427013346535291319797614943835555630842607260499201457085781334586773012208715117764113245469762571890179631438000694841214824258812597701159466094613680036376071718788904264864706629905854753822558071051489206010672165330541485543258815415403387481147364132399255875335904515874613162527117803556244916387041447876650308021579317834251939728026888269604741367439370903567132371031840305640424920525300004557225604120818165443803074922915903743034174405505691755215760797569887608746225723027993733975619944142098202658399341000911322853798562100555084491156295745886651789514448550924335582263775730570295017520548144024915139773105342808530057109643040448537729383455241157866589565257749054003676952532901982909952655598669084311305941937548473846249930887403157977193609305094139976060936754110490724769227503022665786856587197651637876751779143571857875624576911798112968444065936886324318400687636801521744817275808252284648666630092548615537941662009454364162191218833364939321852139912917369357930578845782559495118342282204154341503128765524747915752917107319306299607353555827890072865506042602833236489710143924313541318779717665771264761779419363439919728852708988846041663139890599327081987833257624047105919002878327978928670175183998283025037322477567239786149467693394423044653072816802916226261759028908991385172622993032733)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1882543288761976882782154247770137883670866366053257596035185259132830743493978933]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 310 s13 10752 (Replay.Compact.unpack 310 10752 148075635249793688212081475298998626052591609539256120585332150403477076717723136675094830575140603614725638156195527770318029269112779604385213589565757949151417399068104367522083452502381206695837013839009516605011885408215771804615383302227617020890648994531292969448710372973091282888636122767087431427804570936799654040670741340575590449788423080338196467339749235708627345640372504873833698665287497304841538807075575435687790772579276455316176517433226496563563315071682080105797672899500845189565682455511431447102299911761897810682525505326445038984105243122662254218778780319644245670421145644403327169891027924304992006687739831049694084892062707296334951767159914702311773064379670071735897847966749314005255103531318852368604690643088987457642270685012903789544796415604303104013458812770325793715115225006286525079095877864453640446633293091784911984326291278903105660933822443300771505514676709058445777706522289149611840644931610673301874980348536826861974957505841818416781165214221859272682462939018311610970535210037411431776663536924390737111910515236589059767880952916015983308952358915091236682576799419310071788554419121604889381840970056079268447944111254135473667070840271776092207830524707439942817299321299603384881506813365734775291115391295582138975012940889964317417159582429168662363192876860904606554914751827221767698442569697180137290437155328657111988769794399226051182317436818633215448591706906324494384577054307213693225285954704364200235661861887850089926832585504043031131807793157611498319761240528087173194308020735929853145070696573181317295509121291453302657046340472069466529153058083209338925963173039095776536692780847649937981277960141438330358013930190842719391754104)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634385750201330966192718767499422908368931471062151870021640 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))) 11061
  rw [show get s14 11061 = 32566525367594646634385750201330966192718767499422908368931471062151870021640 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634385750201330966192718767499422908368931471062151870021640)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634385750201330966192718767499422908368931471062151870021640 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634385750201330966192718767499422908368931471062151870021640 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=72 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b49,b56,b61,b63,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b49 b56 b61 b63 b65 b76 b77 b84 b86 b112 b113 b125 b127
