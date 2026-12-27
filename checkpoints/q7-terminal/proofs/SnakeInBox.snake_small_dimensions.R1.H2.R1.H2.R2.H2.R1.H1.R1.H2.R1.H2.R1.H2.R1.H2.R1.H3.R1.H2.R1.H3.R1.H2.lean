import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))) (.fork (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 4374789))) (.fork (leaf 8246941245443) (.fork (leaf 39033266823171) (leaf 21441483431939))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)))) (.fork (.fork (leaf 4374791) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 40133315338245) (leaf 40133852209157))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133852274697) (leaf 653673445696395303623195672580)) (.fork (leaf 18143619719177) (.fork (leaf 44535120011273) (leaf 4227337)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 61028197326863))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4342031) (.fork (leaf 18143082831881) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4342033) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64327134912533) (leaf 4227349)) (.fork (leaf 4325653) (.fork (leaf 30238247673863) (leaf 47832447000599)))) (.fork (.fork (leaf 47832446984199) (.fork (leaf 65426780774423) (leaf 84114854322199))) (.fork (leaf 84114854322197) (.fork (leaf 84118612484121) (leaf 84116464934921))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85214231765019) (leaf 85218258296859)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4374811) (leaf 18143888236565))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18143888236557) (leaf 51129505521691)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4325661)))) (.fork (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 34636831121435))) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870927))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18144022437905) (leaf 53328528793617)) (.fork (leaf 18143888220177) (.fork (leaf 53328528777233) (leaf 53328528744465)))) (.fork (.fork (leaf 713101823203226734181224775704) (leaf 4227361)) (.fork (leaf 4260129) (.fork (leaf 4292897) (leaf 4342049))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428443107331) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628540137479) (.fork (leaf 727958917284660587363893002246) (leaf 34638307647527))) (.fork (leaf 4210983) (.fork (leaf 4358439) (leaf 4374823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (leaf 4292909) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 747749031476021552104815771662) (.fork (leaf 4210991) (leaf 4358447))) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695672337))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 31339772813363) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 66528305684533) (leaf 4227381))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 767577834835439090877182820374)))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 66528439902263) (leaf 4210999))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260151) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 66524279136281) (leaf 66524279119897)))) (.fork (.fork (leaf 772530199529286403885239697432) (.fork (leaf 4358457) (leaf 33539064504365))) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 46734412128261)))) (.fork (.fork (leaf 802244386511814693860875452420) (.fork (leaf 48933972287557) (leaf 51132995575877))) (.fork (leaf 4243781) (.fork (leaf 4342085) (leaf 47834058006599))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 57729259986953))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933166948361) (leaf 57729259970569)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (leaf 62129454063689) (.fork (leaf 66527500640329) (leaf 4227401))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 58829174317131)))) (.fork (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4342091))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391243) (leaf 51132458639373)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)))) (.fork (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4391245) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4391247) (.fork (leaf 44535523156041) (leaf 62127843434573))) (.fork (leaf 44535523155985) (.fork (leaf 62127843434569) (leaf 44535523123217))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 62127843418129)))) (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106603603) (leaf 4325715)) (.fork (leaf 64327672078421) (.fork (leaf 117105840791621) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863304062557166928214507588) (leaf 4325717))) (.fork (leaf 4342101) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526426767385)) (.fork (leaf 119305132515401) (.fork (leaf 851768033450251791294591041560) (leaf 4342105)))) (.fork (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411))) (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725718605909))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 69825364418639) (.fork (leaf 69825364353055) (leaf 866625126424957557949212508190))) (.fork (leaf 4211039) (.fork (leaf 4366867) (leaf 124801751228515))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 15, 111] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4358501))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391269) (leaf 61029942616163)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 62129454243913))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66527500755017) (leaf 62129454227529)) (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 70926621089897)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 67627146567755))) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 59930564993069))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (leaf 69826572574827)) (.fork (leaf 62129856929871) (.fork (leaf 69826572574823) (leaf 62129856897103))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 69826438324303) (leaf 69826438291535)))) (.fork (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 70927023743087))) (.fork (leaf 70926084202605) (.fork (leaf 70926084202601) (leaf 70926084186193))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 68727597867123) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (.fork (leaf 64329148440629) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 69827109511283)))) (.fork (.fork (leaf 66528440377399) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 66528440148023))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826975260727) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 70927023808631)))) (.fork (.fork (leaf 70926621122665) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 137997233119347) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 70927023841403))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4391293) (.fork (leaf 70927023824991) (leaf 69827243729007)))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 4358527) (leaf 70927023841401))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023743073) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590881) (.fork (leaf 70926621089889) (leaf 74225961426947))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 91819355463811) (.fork (leaf 965653078595662189055595044870) (leaf 4473223))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 88520954880137) (leaf 101716168220809))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 980510172086854270676569718796))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 78, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424077) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 114912857825423))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 86321931657349) (leaf 99516339658901))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276)))) (.fork (.fork (leaf 119311307055253) (.fork (leaf 4473237) (leaf 4522389))) (.fork (leaf 118208171548823) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441272983) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 119307280490633) (leaf 119307817394313)))) (.fork (.fork (leaf 88520954814489) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1010224360840251973481320841352) (.fork (leaf 106115288539289) (leaf 123709622067353)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 121506840682651))) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 4489629))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105014166282395) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4571551) (leaf 106113677910169))) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 106113677893785))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123705863938201) (leaf 106113677893777)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 123708011454497) (leaf 124805644050563))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [96, 112, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4506023) (.fork (leaf 128104447402121) (leaf 128104447385737)))) (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))) (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)))) (.fork (.fork (leaf 4506029) (.fork (leaf 96218744414351) (leaf 105015105872015))) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 131403384938639))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131403384938543) (leaf 131404458745999)) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836))) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 105016045559963)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 106115557187757) (.fork (leaf 139100906021037) (leaf 106115557138605))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405487)))) (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 1104319288916514748262704726078) (.fork (leaf 4407743) (leaf 4456895))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489663) (leaf 4522431)) (.fork (leaf 4555199) (.fork (leaf 4571583) (leaf 106115691421881)))) (.fork (.fork (leaf 141300197744829) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124808194449539) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 1119161876109595754168954421316)))) (.fork (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4473285))) (.fork (leaf 4538821) (.fork (leaf 4587973) (leaf 118211393151111))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 4587975)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4440523))) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 121510062301381))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 123709890896077) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462)) (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 4407759))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 123709085556937))) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132506252353681) (.fork (leaf 1148880899717676649354309533776) (leaf 141303419248849)))) (.fork (.fork (leaf 4587985) (leaf 134704738771141)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)) (.fork (leaf 123709890961621) (.fork (leaf 136905641107669) (leaf 4473301)))) (.fork (.fork (leaf 135804653068499) (.fork (leaf 135804653068439) (leaf 1163737994057491022557568614550))) (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 123709622509781))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930377))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 122610379350171) (.fork (leaf 121510733373595) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 123709890978005) (.fork (leaf 123709890977997) (leaf 139103322218715))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 141304224555229) (leaf 123710025195735))) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 123710025179297) (leaf 123710025113761)))) (.fork (.fork (leaf 123709890961617) (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960))) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 129208120270947))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 133606166782051) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134705544192197)))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643239))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136904835899561))) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4555241) (leaf 4588009)))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 139104127639725))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 139104127393965)))) (.fork (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 131407411798191))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4588015)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192074449))) (.fork (leaf 132507057856721) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 139104933028083)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 139104933028069))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092))) (.fork (leaf 4424181) (.fork (leaf 4473333) (leaf 136905775538391))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905775440087) (leaf 1242968575345848894931856703606)) (.fork (leaf 4456951) (.fork (leaf 4555255) (leaf 136905641107641)))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229403))) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4588029))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279))) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 137998441078801))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99516070404121) (leaf 137998977949721)) (.fork (leaf 99517546799151) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 14228217940)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16643981323) (leaf 16912449547))) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 98965710602256))))) :=
  ⟨⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105562780467216) (leaf 138548129792016)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587))))) :=
  ⟨⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 1 16 1 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) :=
  ⟨⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 59 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩,⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 1335363) (leaf 16912449571)))) (.fork (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934))))) :=
  ⟨⟨⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 131953073193006) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 113261777895476))))) :=
  ⟨⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩,⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 113261912113206) (leaf 116560447045686))))) :=
  ⟨⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117659958689846) (leaf 131953610063926)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856))) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576))))) :=
  ⟨⟨⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13825065027) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16643981379) (.fork (leaf 16912449603) (leaf 16913031292))))) :=
  ⟨⟨⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 0 59 0 (by decide)),⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131955086458956) (leaf 138552156323916)) (.fork (leaf 116562057658446) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (leaf 138552693194836) (.fork (leaf 138552827412566) (leaf 136355548954736))) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236427))))) :=
  ⟨⟨⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩,⟨(jointC h 55 0 61 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2727947) (.fork (leaf 2728075) (leaf 3022859)))) (.fork (.fork (leaf 3022987) (leaf 3088395)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481611))))) :=
  ⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),⟨(endpointC h 4 1 37 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481739) (leaf 3580043)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523)))) (.fork (.fork (leaf 3776651) (.fork (leaf 3940363) (leaf 3940491))) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 24764350480))))) :=
  ⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 37 1 (by decide)),⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 2236563) (.fork (leaf 2482323) (leaf 2531475)))) (.fork (.fork (leaf 2695315) (.fork (leaf 2810003) (leaf 3022995))) (.fork (leaf 3088531) (.fork (leaf 3121299) (leaf 3137683))))) :=
  ⟨⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 35 0 (by decide)),⟨(endpointC h 8 1 42 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩,⟨(endpointC h 8 1 59 0 (by decide)),⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3481747) (.fork (leaf 3530899) (leaf 3580051)))) (.fork (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579))) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4137107))))) :=
  ⟨⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4169875) (leaf 2236451)) (.fork (leaf 2482211) (.fork (leaf 2531363) (leaf 2727971)))) (.fork (.fork (leaf 2744355) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3088547))))) :=
  ⟨⟨⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 38 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3481763) (.fork (leaf 3580067) (leaf 3678243)))) (.fork (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675))) (.fork (leaf 3940387) (.fork (leaf 3940515) (leaf 4071587))))) :=
  ⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩,⟨(endpointC h 16 0 47 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4137123) (leaf 24764596270)) (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918)))) (.fork (.fork (leaf 27448950830) (leaf 28522692654)) (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 30938611758))))) :=
  ⟨⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 25 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 34159837230) (leaf 22348726324)))) (.fork (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 25569951796))) (.fork (leaf 25704169524) (.fork (leaf 26912129076) (leaf 28522741812))))) :=
  ⟨⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩,⟨(endpointC h 25 0 62 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 32280838196) (leaf 33354580020)))) (.fork (.fork (leaf 33891450932) (leaf 34159886388)) (.fork (leaf 24764661814) (.fork (leaf 25301532726) (leaf 26912145462))))) :=
  ⟨⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 38 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28522758198) (leaf 29328064566)) (.fork (leaf 30133370934) (.fork (leaf 30938677302) (leaf 32280854582)))) (.fork (.fork (leaf 33354596406) (.fork (leaf 34159902774) (leaf 17516986432))) (.fork (leaf 18322292800) (.fork (leaf 20335558720) (leaf 20738211904))))) :=
  ⟨⟨⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 25 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20872429632) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 22885695552)))) (.fork (.fork (leaf 23019913280) (.fork (leaf 23959437376) (leaf 24093655104))) (.fork (leaf 24764743744) (.fork (leaf 25301614656) (leaf 25704267840))))) :=
  ⟨⟨⟨(endpointC h 31 0 26 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 42 0 (by decide)),⟨(endpointC h 31 0 49 0 (by decide)),(endpointC h 31 0 50 0 (by decide))⟩⟩,⟨(endpointC h 31 0 55 0 (by decide)),⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 27717533760) (.fork (leaf 28522840128) (leaf 28791275584)))) (.fork (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30133452864))) (.fork (leaf 30938759232) (.fork (leaf 31475630144) (leaf 32280936512))))) :=
  ⟨⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩,⟨(endpointC h 31 0 13 1 (by decide)),⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩,⟨(endpointC h 31 0 37 1 (by decide)),⟨(endpointC h 31 0 41 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34159984704) (.fork (leaf 2236483) (leaf 2482243)))) (.fork (.fork (leaf 2531395) (leaf 2695235)) (.fork (leaf 2728003) (.fork (leaf 2728131) (leaf 2744387))))) :=
  ⟨⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 61 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),⟨(endpointC h 32 1 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 3022915) (.fork (leaf 3023043) (leaf 3088451)))) (.fork (.fork (leaf 3088579) (.fork (leaf 3121219) (leaf 3285059))) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481667))))) :=
  ⟨⟨⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 59 0 (by decide)),⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481795) (leaf 3579971)) (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3940419))) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619))))) :=
  ⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩,⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4137155) (leaf 24764842060)) (.fork (leaf 30133551180) (.fork (leaf 20738326606) (leaf 24764858446)))) (.fork (.fork (leaf 25301729358) (.fork (leaf 27449213006) (leaf 30133567566))) (.fork (leaf 30938873934) (.fork (leaf 32281051214) (leaf 24764907604))))) :=
  ⟨⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩,⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301778516) (leaf 26912391252)) (.fork (leaf 28523003988) (.fork (leaf 30133616724) (leaf 30938923092)))) (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 32281116758))))) :=
  ⟨⟨⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25302007920) (leaf 30133846128)) (.fork (leaf 30939152496) (.fork (leaf 32281329776) (leaf 33355071600)))) (.fork (.fork (leaf 24765202552) (.fork (leaf 28523298936) (leaf 30133911672))) (.fork (leaf 30939218040) (.fork (leaf 32281395320) (leaf 33355137144))))) :=
  ⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩⟩,⟨(endpointC h 59 0 37 1 (by decide)),⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322784380) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 20872921212) (leaf 22080880764)))) (.fork (.fork (leaf 22349316220) (.fork (leaf 22483533948) (leaf 24765235324))) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 26107412604))))) :=
  ⟨⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 37 0 (by decide)),⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (.fork (leaf 28925984892) (leaf 30133944444)))) (.fork (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))) (.fork (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 4374789))) (.fork (leaf 8246941245443) (.fork (leaf 39033266823171) (leaf 21441483431939)))))) (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)))) (.fork (.fork (leaf 4374791) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 40133315338245) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 653673445696395303623195672580)) (.fork (leaf 18143619719177) (.fork (leaf 44535120011273) (leaf 4227337)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 61028197326863))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4342031) (.fork (leaf 18143082831881) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345)))))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4342033) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))))) (.fork (.fork (.fork (leaf 64327134912533) (leaf 4227349)) (.fork (leaf 4325653) (.fork (leaf 30238247673863) (leaf 47832447000599)))) (.fork (.fork (leaf 47832446984199) (.fork (leaf 65426780774423) (leaf 84114854322199))) (.fork (leaf 84114854322197) (.fork (leaf 84118612484121) (leaf 84116464934921)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231765019) (leaf 85218258296859)) (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4374811) (leaf 18143888236565))))) (.fork (.fork (.fork (leaf 18143888236557) (leaf 51129505521691)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 4325661)))) (.fork (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 34636831121435))) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 53328528793617)) (.fork (leaf 18143888220177) (.fork (leaf 53328528777233) (leaf 53328528744465)))) (.fork (.fork (leaf 713101823203226734181224775704) (leaf 4227361)) (.fork (leaf 4260129) (.fork (leaf 4292897) (leaf 4342049))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628540137479) (.fork (leaf 727958917284660587363893002246) (leaf 34638307647527))) (.fork (leaf 4210983) (.fork (leaf 4358439) (leaf 4374823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (leaf 4292909) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 747749031476021552104815771662) (.fork (leaf 4210991) (leaf 4358447))) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695672337))))) (.fork (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 31339772813363) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 66528305684533) (leaf 4227381))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 767577834835439090877182820374)))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 66528439902263) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 66524279136281) (leaf 66524279119897)))) (.fork (.fork (leaf 772530199529286403885239697432) (.fork (leaf 4358457) (leaf 33539064504365))) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373)))))) (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 46734412128261)))) (.fork (.fork (leaf 802244386511814693860875452420) (.fork (leaf 48933972287557) (leaf 51132995575877))) (.fork (leaf 4243781) (.fork (leaf 4342085) (leaf 47834058006599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 4211015) (leaf 57729259986953))))) (.fork (.fork (.fork (leaf 48933166948361) (leaf 57729259970569)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (leaf 62129454063689) (.fork (leaf 66527500640329) (leaf 4227401)))))) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 58829174317131)))) (.fork (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4342091))))) (.fork (.fork (.fork (leaf 4391243) (leaf 51132458639373)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)))) (.fork (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4391245) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))))) (.fork (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4391247) (.fork (leaf 44535523156041) (leaf 62127843434573))) (.fork (leaf 44535523155985) (.fork (leaf 62127843434569) (leaf 44535523123217)))))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62128917192781) (leaf 62127843418129)))) (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746))))) (.fork (.fork (.fork (leaf 48934106603603) (leaf 4325715)) (.fork (leaf 64327672078421) (.fork (leaf 117105840791621) (leaf 841863304062557166928214392852)))) (.fork (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863304062557166928214507588) (leaf 4325717))) (.fork (leaf 4342101) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))))))) (.fork (.fork (.fork (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526426767385)) (.fork (leaf 119305132515401) (.fork (leaf 851768033450251791294591041560) (leaf 4342105)))) (.fork (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411))) (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725718605909)))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 69825364418639) (.fork (leaf 69825364353055) (leaf 866625126424957557949212508190))) (.fork (leaf 4211039) (.fork (leaf 4366867) (leaf 124801751228515))))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4358501)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391269) (leaf 61029942616163)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 62129454227529)) (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 70926621089897)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 67627146567755))) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 59930564993069)))))) (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (leaf 69826572574827)) (.fork (leaf 62129856929871) (.fork (leaf 69826572574823) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 69826438324303) (leaf 69826438291535)))) (.fork (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 70927023743087))) (.fork (leaf 70926084202605) (.fork (leaf 70926084202601) (leaf 70926084186193))))))) (.fork (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 68727597867123) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (.fork (leaf 64329148440629) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))))) (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 69827109511283)))) (.fork (.fork (leaf 66528440377399) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 69826975260727) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 70927023808631)))) (.fork (.fork (leaf 70926621122665) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 137997233119347) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 70927023841403))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4391293) (.fork (leaf 70927023824991) (leaf 69827243729007)))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 4358527) (leaf 70927023841401))))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023743073) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590881) (.fork (leaf 70926621089889) (leaf 74225961426947))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 91819355463811) (.fork (leaf 965653078595662189055595044870) (leaf 4473223)))))) (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 88520954880137) (leaf 101716168220809))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 980510172086854270676569718796))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 114912857825423))))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276)))) (.fork (.fork (leaf 119311307055253) (.fork (leaf 4473237) (leaf 4522389))) (.fork (leaf 118208171548823) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441272983) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 119307280490633) (leaf 119307817394313)))) (.fork (.fork (leaf 88520954814489) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))))) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1010224360840251973481320841352) (.fork (leaf 106115288539289) (leaf 123709622067353)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 121506840682651))) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4571551) (leaf 106113677910169))) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 106113677893785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123705863938201) (leaf 106113677893777)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 123708011454497) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4506023) (.fork (leaf 128104447402121) (leaf 128104447385737)))) (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))) (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)))) (.fork (.fork (leaf 4506029) (.fork (leaf 96218744414351) (leaf 105015105872015))) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 131403384938639)))))) (.fork (.fork (.fork (.fork (leaf 131403384938543) (leaf 131404458745999)) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836))) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 105016045559963)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 106115557187757) (.fork (leaf 139100906021037) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405487)))) (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 1104319288916514748262704726078) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4489663) (leaf 4522431)) (.fork (leaf 4555199) (.fork (leaf 4571583) (leaf 106115691421881)))) (.fork (.fork (leaf 141300197744829) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 1119161876109595754168954421316)))) (.fork (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4473285))) (.fork (leaf 4538821) (.fork (leaf 4587973) (leaf 118211393151111)))))) (.fork (.fork (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 4587975)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4440523))) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 121510062301381))))) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 123709890896077) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4587981)) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462)) (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 4407759))))) (.fork (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 123709085556937))) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))))) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132506252353681) (.fork (leaf 1148880899717676649354309533776) (leaf 141303419248849)))) (.fork (.fork (leaf 4587985) (leaf 134704738771141)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)) (.fork (leaf 123709890961621) (.fork (leaf 136905641107669) (leaf 4473301)))) (.fork (.fork (leaf 135804653068499) (.fork (leaf 135804653068439) (leaf 1163737994057491022557568614550))) (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 123709622509781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 122610379350171) (.fork (leaf 121510733373595) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 123709890978005) (.fork (leaf 123709890977997) (leaf 139103322218715)))))) (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 141304224555229) (leaf 123710025195735))) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 123710025179297) (leaf 123710025113761)))) (.fork (.fork (leaf 123709890961617) (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960))) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 129208120270947))))) (.fork (.fork (.fork (leaf 133606166782051) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134705544192197)))) (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136904835899561))) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4555241) (leaf 4588009)))) (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 139104127639725))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 139104127393965)))) (.fork (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 131407411798191)))))) (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4588015)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192074449))) (.fork (leaf 132507057856721) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 139104933028083)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092))) (.fork (leaf 4424181) (.fork (leaf 4473333) (leaf 136905775538391)))))) (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 1242968575345848894931856703606)) (.fork (leaf 4456951) (.fork (leaf 4555255) (leaf 136905641107641)))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229403))) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4588029))))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279))) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 137998441078801)))))) (.fork (.fork (.fork (.fork (leaf 99516070404121) (leaf 137998977949721)) (.fork (leaf 99517546799151) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 14228217940)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16643981323) (leaf 16912449547))) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 98965710602256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 138548129792016)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 1335363) (leaf 16912449571)))) (.fork (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 131953073193006) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 113261777895476)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 113261912113206) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 117659958689846) (leaf 131953610063926)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856))) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576)))))) (.fork (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13825065027) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16643981379) (.fork (leaf 16912449603) (leaf 16913031292))))) (.fork (.fork (.fork (leaf 131955086458956) (leaf 138552156323916)) (.fork (leaf 116562057658446) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (leaf 138552693194836) (.fork (leaf 138552827412566) (leaf 136355548954736))) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2727947) (.fork (leaf 2728075) (leaf 3022859)))) (.fork (.fork (leaf 3022987) (leaf 3088395)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481611))))) (.fork (.fork (.fork (leaf 3481739) (leaf 3580043)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523)))) (.fork (.fork (leaf 3776651) (.fork (leaf 3940363) (leaf 3940491))) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 24764350480)))))) (.fork (.fork (.fork (.fork (leaf 30133059600) (leaf 30938365968)) (.fork (leaf 2236563) (.fork (leaf 2482323) (leaf 2531475)))) (.fork (.fork (leaf 2695315) (.fork (leaf 2810003) (leaf 3022995))) (.fork (leaf 3088531) (.fork (leaf 3121299) (leaf 3137683))))) (.fork (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3481747) (.fork (leaf 3530899) (leaf 3580051)))) (.fork (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579))) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4137107))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4169875) (leaf 2236451)) (.fork (leaf 2482211) (.fork (leaf 2531363) (leaf 2727971)))) (.fork (.fork (leaf 2744355) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3088547))))) (.fork (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3481763) (.fork (leaf 3580067) (leaf 3678243)))) (.fork (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675))) (.fork (leaf 3940387) (.fork (leaf 3940515) (leaf 4071587)))))) (.fork (.fork (.fork (.fork (leaf 4137123) (leaf 24764596270)) (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918)))) (.fork (.fork (leaf 27448950830) (leaf 28522692654)) (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 30938611758))))) (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 34159837230) (leaf 22348726324)))) (.fork (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 25569951796))) (.fork (leaf 25704169524) (.fork (leaf 26912129076) (leaf 28522741812))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 32280838196) (leaf 33354580020)))) (.fork (.fork (leaf 33891450932) (leaf 34159886388)) (.fork (leaf 24764661814) (.fork (leaf 25301532726) (leaf 26912145462))))) (.fork (.fork (.fork (leaf 28522758198) (leaf 29328064566)) (.fork (leaf 30133370934) (.fork (leaf 30938677302) (leaf 32280854582)))) (.fork (.fork (leaf 33354596406) (.fork (leaf 34159902774) (leaf 17516986432))) (.fork (leaf 18322292800) (.fork (leaf 20335558720) (leaf 20738211904)))))) (.fork (.fork (.fork (.fork (leaf 20872429632) (leaf 22080389184)) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 22885695552)))) (.fork (.fork (leaf 23019913280) (.fork (leaf 23959437376) (leaf 24093655104))) (.fork (leaf 24764743744) (.fork (leaf 25301614656) (leaf 25704267840))))) (.fork (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 27717533760) (.fork (leaf 28522840128) (leaf 28791275584)))) (.fork (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30133452864))) (.fork (leaf 30938759232) (.fork (leaf 31475630144) (leaf 32280936512)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34159984704) (.fork (leaf 2236483) (leaf 2482243)))) (.fork (.fork (leaf 2531395) (leaf 2695235)) (.fork (leaf 2728003) (.fork (leaf 2728131) (leaf 2744387))))) (.fork (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 3022915) (.fork (leaf 3023043) (leaf 3088451)))) (.fork (.fork (leaf 3088579) (.fork (leaf 3121219) (leaf 3285059))) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481667)))))) (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3579971)) (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3940419))) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619))))) (.fork (.fork (.fork (leaf 4137155) (leaf 24764842060)) (.fork (leaf 30133551180) (.fork (leaf 20738326606) (leaf 24764858446)))) (.fork (.fork (leaf 25301729358) (.fork (leaf 27449213006) (leaf 30133567566))) (.fork (leaf 30938873934) (.fork (leaf 32281051214) (leaf 24764907604))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301778516) (leaf 26912391252)) (.fork (leaf 28523003988) (.fork (leaf 30133616724) (leaf 30938923092)))) (.fork (.fork (leaf 24764923990) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 32281116758))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 30133846128)) (.fork (leaf 30939152496) (.fork (leaf 32281329776) (leaf 33355071600)))) (.fork (.fork (leaf 24765202552) (.fork (leaf 28523298936) (leaf 30133911672))) (.fork (leaf 30939218040) (.fork (leaf 32281395320) (leaf 33355137144)))))) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 20872921212) (leaf 22080880764)))) (.fork (.fork (leaf 22349316220) (.fork (leaf 22483533948) (leaf 24765235324))) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 26107412604))))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (.fork (leaf 28925984892) (leaf 30133944444)))) (.fork (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159094112616011870430550123876353,43893531317140859200334999466348547,513829190448619188720340998,37192959956870736809995,29856974738307892275596510602104845,244597423605448176702958263867608043539,51427902872695093974272746976230407924914214226010819558379558,244597423605448176703030374238472605767,29858083935002714665165517558812746,297767599082865471574570125482344321113,249914984625695158228834904699001540699,337644682622688423273183280481670402197,337644439144631823594504201035474407585,26611551472501694385986224773140677,20771693305280312827445610525757639,297767599082865471574570125480465273032,200727545178449032575217684647669960910,1911588589766211018007340781789,165507141555467198564060945406833201374,2535586541190792238241093783775,3644649027684030516660369002720,90988513429887672915522335409682445666912422367460,51427902872695093974272746977366401126084364864511451104284901,43974660955555465882030788471492838,204715715923834479875035254791665914099,180786690887054981592196098807461843194,149553809140661558738983695400130842879,2795589178279578608743152335584827031729545696354209435913,43567507215594198805125342282715468,38944762041267400733681391961641300,252573765135816230549585931142220648825,18256080217365912373479318407614869,42512821916204311943080085215842710,694494260031045305145744858446818013425355408697495991,93546453467526608187569197634639948362940459422143,30830520495764038548345119040770498,180786690887057399296261342489443832264,160190229730739128220425422012573553099,225985959915699185630443369616426799565,15421794619725329656615130108178353374706285575835392791361102177128285871932357284302,252573765106100831984798803976665862609,16227383606804815303860664960029138,180786690887057399296261375476134842836,4536095224758256227553485590997,32886730854116157514563312765433374896712696566233,297767599241321796603098800669432222171,249914984625687904231195323970551976412,25151990491887668129870123727786462,329669314529127012267222960764056244703,20771524945435118148133764784984545,40161567950068951842328705229722084,126335341524810708152854659480034068144652968558468083840912614307525894208438013623079401,334986226631124635566015799560618381802,14929438218943998222206473618592237,244597423605448176703030321470236004846,2003742100504141348433523020457272126476783,568963797782518872805162040484856127816060280393445281013261379293836789843080170971760554082792318243320,6081663732602675316261172925494937220195991768715797107199]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4858897673630954992972128193348187861852593488931856597831620634942776847017018497026047504808608883926673373736140687338429506223236522846665703013610035189526438188188417781584813924357673362995506492047333140928261870496521994520873205499685007593847220234478161423602020644421838285478816284163050589862375370298678295862403479483115935794439632815101286802540707190165274510625260886945345950267572133830922311907544512774758536197535975465013349171556276874872280186021534094743031219293978111511999303585250290027124356220851338298791302607566651353858722223861422476140282800846160988381626009931356957533168554097251674255454394679349925660016477473638294759961495015683272878408895709620400183808417224202868169361601094590798089712894456465282886804424225413195366510181101063661247352772270243585309287445634437033148943087755877398981596902089738604104840300165480710088147318472211214159213432115765811480609746568983058604079945445459986054572715055317964100129666323107452531952076199725840956236298911241406604617050309896658060179197228546885482262974821471148052325407100439030767831077714690839017481708672267081098411434677986095085971812720183715599798201707926724134310069199657329658526468610107174883204702517943273370695939579245930125693405951835155582067672856031232777372840153385050154210334817893001299248282691846615797223175812358892444660419350383498708249234194203172137525807100046672226400714124622316163288703817427829116782205702357866100286257465290164001496480550531727952575046671793339595217308982640762902076139399294513830007327156122599467066298098830671555783162605183303776460674277563163737158779592172959974332936803250056521003463223489676321834739655959001242490472512819409738415984821502416788502210133261350749641956286365036116077634360223355552301565831443958396140996227367839296743224125645957014288919443292324949285802456060123767959204735308042020355117205549714038164187112402547552240642674504580943761162741619960343928922781902997192087646952473308053349865064906407411061184148847217818703994066302686726545339878906545156856812606415634697982172369724611411102767034144714312455954234457067787908886140861550982426279859856584871611305465154172544409832564027230609949269744902327817143737101896067456279616511410040847119953751249612279129569028329619991428397489576668505352385690585398242524790453994363732825586041254447850501683982099546553168941726779124996996548819061631332631446302088233422070487867751283749801748069803557752094319126139714039825275014573735512812632274239964926827573768581485801896802618330883271977707498627803350194643350022470855009733655155904300585127658248689014975489524019549520910336209191682130143759621744527109411519108280390245383499383725642632962173837621766125090081889842468014561463545834251721669644226405882439261022166741415082390112175783506263295649059019145598749682220625917972560619600745189405243711735590811569852481369264017855197346706853602071501434173141868584991131278421505356900707661747325626)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1034939119228317700171483153959971116270113800874257023093716232756430819815304802717930164748,15421794619725329656615130108178353374706017945112278537582947893239140074278338761430,15421794619725329656615130108178353374706017950559456811678357502267032934869411369761,9220235562615784261730175937934019115115461842405218358097,1034939118742709778045144239312515111087880110590329053347169397823423667137797015981366252397,8478221252781649480353440176577653362194130749425682660395155627428657885059330031952576924652450,38944762046103104174287087970194354,1034939117771249341091165536807540146491647859320148371019145414312101329655981782399325869028,69453655358315973923378858846892863637840348306115792883903867766239684406761750133432642866013344753,126335463134316223302390161991650099112169643592481804953321244160972457436461846237877241,1125517036452122102261984367423587498516898990200230911]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 364381845731984906263043505836779529714200375944000779616291416035624565887185673698004150185697486005774926331268697440487336994760678403243198818981800482867307137215897847112542819964566645558904083512248592056579558494666324438222716047765975992807617302741011139210672220383762823338960897081324532775009701097521901940092174436554569444715631647417157704156813754669101071907229590736637649918766369374261669115495717139573980771888017980440196595412909133872587870498179564036936857448253311816463562428179742365514522456748172359383633799016214740393201219869341907109706720935417700228933217759171110211317820274978748095726304603518989437506041261002016720127795188499636124256946685016417608730442448381938110282181348590019633790665602973753668708982657109557862943906031508361128006967206043770064548451432013374921227068481517752077960124544318210530068835393663798400960484027905827272661573756898606205043814412653437485130805047570883445854889929250762739591380421665564975358243756150248722922845022121961399105595316995012041325761492139749768718179366531521944418539303780609129229015574937116558311107417562533730302096063716324126958880021992608860638251494938871381977160174105488845819005451401421974257027446876211529600269538455728010693001988951145748100347279697785939249347206956887485126114619803866152464923008904148208353242943384275522852290738935191993653984298976257244943518988861608921333537932093098613279782025161477636279119903805979649775588066028703356372932809163667984145108336392682576456707417895343775866050209716181826867890578965233428549325126534803928625998012250304980381407878731705804812499437275642742682483943671049374190472036014582803822473939465088998060400544886600224805888741497426943357698362985246065523593503076038577444259295104240648821447359404193414158466987085546700550790606048883998391238227083519871689630954855725287164870566349642573466171971523072652888980204247129861365790589387523392987598429426366055192746274423183454363580145926596073448261677696093068420956140487233841767267865010120271954505206617494920729786450442995821303994328190739127198707869683431634857555255398001040037669191964999879402302322341694544857295358334378212123499225784860344159142034899273809426639373006499024576925393237757725787777674564751444039469256735567937128951787480273827829727475196433373389624628264047727742209978277334526670992744026097866697017461167985894699947002131400130303784038075713102043017566842481734857335906019803282464322834081645791012244309014969648347723807487570223910519241100438748399512369608931909744097774286689618425508187320331828092319753208879072062145549477465975695006978511079836177794923947286368203165541614531069003543435868401569473531108273123664145976762298276731008827135130995192)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [22068687851214777970012097658524820,40891873363221060489675871935042710,204715716399240931661029344854877541528,43567269502090665129625028923593882,297767599082865470393924452771432502427,252573765581478272060221599536183153821,4753999269073820604872522732702,281811994949073091083036218040371123359,34400878286054996355003299541554338,334986226631124635566015735788138665123,140940973220,145237709989,3644650234838908657026756777128,19982861662626053416401790695795479808386798762,281815159004971260743622292214492959917,337644439194149424428049649083057312944,3644650234838908665822849799345,337644682622678749505226878858565653683,24989711405599679413259709092336821,147387618486,42269670743487100654289191162680506,29856974738307892383682901658997947,146314007742,139865003199,310727143239329597863498945,3347527697054309484932488565955,146311648454,334985983202574757716887362800646362311,142013273288,27304225998921011303625,3644632100508856551023087981770,3288099320137791868688260273355,3288099321908733349556975441100,1484759985806680735895459857299617038740705919328589006,3723878398533872701730916635857,30506011848043778176203174583112915,2991094064391856910206391096533,3268289863133344097525284803798,232140322929415510847558871,37929982867170267763932,304676610768885474111001821,2206991148294064896001969964121238533673771585601999574241,1644360053834124851057981014944967000495333,2177964678688214697677821434983189379028199,26936109646286007343011323707790570,2341300876828104719811334990829858818790635,43162096766047774152942870219265260,751328401830199965595201289394025873053751355124290799,220668398865760987745790957904384791793,43242750948432238402841872903017715,180786690857339584946068513693184038132,29856964834787577992554311409112309,40242836255903469238386607995000056,29858083935000943687662457752917242,271180037251692689122488069898568996093,281816538773338266188432059822844941569,904926329428343844439980316893601209182872402395364743913557001940618723212023592479875194899295443162370,111011452503991632429347731720479661140848984759525408075137018671930896576090530906754339552165958915,265862476172014914599720371986606068998,244597423605431250413191978365706736910,1644360053834124907879560590187592115754255,265862395022569459364472591800288679184,265862475835286759219624245176182510866,32454242362093741088905258800256277,265862476172013705378752852179152278806,38944454997077333360948870497735961,2003742094175831478059071972453712238384413,38182514112874553384027644815468784667021469044803429375440567260880022456061836947869762664340235784884536808738,4912455596463784758257670165796,2911758289621937579575088452901,36348583891762914624395108503524648,297766625527204496884829701561064101161,38182514079275921193659092694267536129046537653841474228394609465798318051936393483380295584882430520484271035691,2504627776457083889428273678758212391048495,180786691213871151963536491380830639408,289791500822561956476607493682885170481,38944762046103104066176506045404467,149533594932,337644439194159096572332202881644893493,244597424051106590845695162835050861879,244597423595537402833829644264231376184,7405832655303098032860190200639126858159774909499028280634,4952060006904763897976056321339,41657524977320113908159717963498964063937754142015,2795589178279578608735842149644263346977369473755260228928,42594189297145527381072347183256898,4912455596463820795857493038403,244587769029903480873579303445681706310,329669314529129430118844100839923422536,29856974723800339286011030179059017,244588337076025290608459886472533022026,152295809934270982501730497383100999688329905136069585439693455329610834175691877599906335907402814795,44542568424457712653901311507502413,206045106198739534249954757431967028559,38944613459447729001544549563110738,23447356888771741744569669006988629,41945152189828673927506035142104406,27099339509208760423651869536490840,372204367044940739490769006057225262427,220668399459952862018772237913366631773,2562387610757273638353553059442701878214520350267886318210709346387419774742022255842840130863013551645580134439723799902,2733473160643470340087429076319,4555904682500627811459051951456,30830976061325863755319075577107811,30830976061325863755319076650915174,999813279286761791826310117152228161210990778504025449,3268289863133308068728265839978,30506011848044368562085525836174699,200727545010068633427437175704557557102,150108559209487970577357995155983378322976735705176373003267684723200881176492501676682822730379761008,30830530399284353119650679734310258,38944613459448024221507322953864566,2373977959347879584934389398718513078211961,26611551472501694331934218119288186,3941850149484205748954369037691,4476666848432088471460024292732,29856974723799453788243500499113341,30506011848044368562144912618558848,24502874109260193320881697697502597,148460836230,24502874146735860711267074377717127,204715715824799277322554708348766393736,24503042575498092871262468245460361,38182514085995702466497281142991883496061700310209644155882479573734350309986230181002624047856335644103268701581,5031294213457524220588436395406,220668398984575424452448907742681634191,22392612138036380899976930207602064,29856945022911245589494672979957137,244597423595537402833757533893366814098,1101580559825538042718301262144090851154053824177018262,26936099741556029352577140663915930,1229689317044125454969716696317815835221825418896976499117794187489289216984754902943343252698965398328731,38182514081516212982215014970239744712806009043505120203780242658059317368596166963360241723042199971954663429535,265862475865002157194043504385235359139,38944454997077333451023074685097380,380176407275923842260080016913644009504578146004178341,180786690877146625427060612515202602406,1644360053834124834132871930343372253205927,180786690887057403723516010550748517800,149014933847096464615349604310989779387952173072592303072619084930601803561213599372730756758462076330,134470283181828374355261384539073572209962262992299,206045106109543777467506061348937242029,34401264537855543892709526683784624,42837340469862738669863241236420022,43486615319706200879726026239841719,152569216274868858992277060161490702358999051314931236994246676655412078300591799590309275054530696634,150381965550085847067904557934373080993645881884038024557820906049002125301392423667085761877507642811,43812025250645402905723453286258108,149835152868890094086989292646158887399959611609177257736278748908005535935913365343939574199845721533,150928778231281600049175543759717698082636196324623863954491634211210512435513053305551330788357248446,152569216274868858992454920430055914106651073397793773281810962166017977184912585247968965671124538815,151475590912477353030268669316497103423974488682347167063598076862813000685312897286357209082613011904,44461359499843887198057040104986049,44623698062872319335597100512646594,45110475893359959425771834543510979,45434994447018386152554990564087236,138791065029,138791327174,138790016455,138790802888,138791851465,138791982538,138792113611,138792637900,138792900045,138793686478,41944676733798531495709248820712911,139867362768,139863430609,139865527762,139865789907,139866576340,42269195287456958222492404841289173,42269433000960491897992718200411606,145237448151,145236661720,145238234585,145238627802,145238758875,145239283164,147921308484704958652985492928865756957623566274283160566841914116790928177293125753459309553356707293,147921308484704958653163353197430968705275588357145696854406199627396827061613911411119000169950549470,146310075871,146310862304,146311386593,146312369634,146312435171,149014933847096464615171744042424567640300150989729766785054799419995904676892813715071066141868234212,44218049870799285927118155486926309,140937172454,140939400679,42593713841115384949275560861865448,142010914281,142013142506,142014453227,42918232394773811676058716882441708,143086884333,143085049326,143084656111,143084983792,143085573617,143086753266,143086949875,143087015412,143087277557,143087408630,144159970807,144158397944,144158463481,144159512058,147384473083,147385390588,147386439165,147384997374,147385914879]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4070440261107398826108959740705910399036459984330877829322923157933988028421313411451732380808944599144391678033966058014878851818098994782194674036977872892902193155733584307926033513157329356129396093095560375654542023639774910905439358080522723612360584865754345227192805884764535478732430347352125193032333116883060156725333454378322543033579356049623470432839848624665111092160228679501653912224231860424438870731739057044286547278531870648908784349217097564291842579283817636046544480061956228837611764659290668735899802183555400813780762178750481689036037520033568385855678092039386843032638147248922492632881219826177387020344258137174567920464287778221520339967206635977922367636548340449912448512339811183159299444002052778034546101254827132400528292163922899062904605199059055663304589304030759119673708997406819062976177366986542744361106946864608796679151405339033756883333972514858147026459615958726404550225481628241174612061440773223646338635735244276053100188806731647936630046940040486219547508354646208664874584826699660278278984033490598582370274759235480745695461506787943804729982569543652264142978864836457996830182213584547771803534339305084561850773053118500635568704789622059031724859726588922001772763299731749870018163539960746442865320286582533578773138516698211889750969798604610937355788797106420314184665233543315132593205396761680261873083771430707222520030579579176284918190486857256376115767479572299923671383733517279457939232756389587473166437040931005054978772341565074688144705289892276222009233134996391293300612147022179093230937518827471565117695152830938067414445554116854213368488577333427443733048538509484687323895528301700974775440277214016596716202963110475435211985306757279044160505123893123939299198131218469758190002437906505323979466025393147070469165731521000013604485363168649848633201576455349308801659211049205318643303485124071564522932692175294991299968465442018975414421870865112572244722589238928335965119284736206566064670307818070687113594067035001246171172697138506347908320301943666148559391977677645651847563609253883061207743985275231847387122438570553987535261916102507462985785163402824479616467255246024178514876280482036186319104940929534333543477047536484421489004712402489811810530630976960402956012816760175351618049153779972105639817840241142464112378931209244912552418957114619646271529034916817657288259893708754622037312983316369233067417690231581368787035414622774425298582070078592032055773201370360256448195868848150900004869644343640071440145353128771442546061753089661859726966038510973823954538115280706860073432688496635721749437687408147026833500655274984607977783655398140875039502379046589798142791169718389497258041645903415850666720725653406799301980593985207306091935667240191565240953637758277246937656229143036101847268214163304118735224433752812443422276491569855772951228231544218854709343517972986299385909537726791705823130955044374164580806133688872479598724741936476481454969309814958719819230103463965599469143285457363080164092077316860890927418542558916883287921818313997227572106967671718660541161267068715828484541102460772807037109147311444095354922295308558635119131574447856523472453319628739659771163588560821345617416174307843487348977248451359921227227028775490693662995711003055258525919756803158247226952883838508980268287027733657624795334929528085799283593759971715044766714092771147497670656079891946114851377030975397192908412134542761405501108249818586857109862584699057650312502234364040882557634375791605364640644095138094022612531493496857306204550807883643334908928922428015648902822831302440048890026651361816593958950940407750487148618039769884573991713146746113821287969634618098012993560297720738445293482367187818931822130899768297291733609569569935006014355976241949)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [147387487744,147384342019,147384407556,147387094533,148458673670,148457952775,148461098504,148458739209,148459918859,151202184571879476539544246269542189005653320420622979221480570026405857676092189638294579318891288077,44867086978116139380684467528078862,149531956751,149534316048,149533398546,149533660691,150607009301,150605698582,150605436439,150606222872,150606943771,153389435296662488463916748496659810371006489851516191657906340632815810675291565561518092495914341916,153389435296662488464094608765225022118658511934378727945470626143421709559612351219177783112508184093,42269848960903835281478738002482718,42594367514562262008261894023058975,42918886068220688735045050043635232,43243404621879115461828206064211489,43567923175537542188611362084787746,127616597381139409817474135336864093731,42837994143311386508185462827783717,42513000181990477314493308056507942,43163225779453746131677400647472679,43487744333112172858460556668048936,42270799756893072633023721590887977,151547569558994949788781544544769545770,42189689927937241304551167257417259,41946301012693421259463800241985068,152876797574589324141926698456850830893,44217594224227918884573400583509550,44542112777886345611356556604085807,44866631331544772338139712624662064,45191149885203199064922868645238321,45515668438861625791706024665814578,167498630502384936122017563281205630515,44542132587345121000604190248212020,44461220852975272587126889360791093,44217831937731452542039522345358902,146230658288971620890431637675098117687,45515925961823639690518998765475384,44217990394058842542234905365321273,44867027501375695995801217406473786,156864482255270293048355539223127791163,45435014256477161523720047385777724,40242836246231619887554211526121021,110464639822795879448239784777050928855331103808027922841010376213454433985842723691391015002355340862,13551202698241166068035611782285114885357542084903003915421999349600939523448551136078410589738559,26936753373896771997326899487872576,37159692081219635016118158491752001,30830976061325863755319075576124994,29857420399139886651724736125900355,3644646609242095408873055229508,32291636424574613711617968346076741,2852329916837526664636671989318,4417277155666058993050818909767,30830500683885788332523516058834504,3723878398533908730527935632969,3723878398533872701730916669002,3723878398533908756916214699595,3723869935610413541557664486988,3763492480381300689683561190989,3723878398533908756920510715470,2614577723545570838075144279631,3466348180898894755140371158608,3644650234838872628229737813585,4417277155518394959670354581074,2674044787859293618926168249939,4753961791930654664802058638933,4753999269073784576075503769174,4912455596463784758257938601559,29856974740725743914825768683083352,3941850147122770305940413683289,3307908780684068547398021355098,3307889435804919377075756275291,3307908778618033211142551574108,3307908780684086572792720856669,4991683760158784831759117456990,4991683760158820860556136420959,3723878398533908756920509666912,3248480404358026903089242707553,3248480404358026903088705836642,3347527697054273456135469602403,5031297842006212819711761978981,4991683760158820886948710454886,4991683760158820886944415487591,4991683760158820886948711503464,3288099321908733349558586054250,3288099321908679299764377228907,4555904681762703998716461061741,4555904683533645479585176229486,215350837716757361802056450171237144175,4753999269073820613670764811888,4753999269073820613670763239025,4575714142308998702819847902834,4753999269073820613668615755379,4912455596463820795851050587764,4892646137688395506226247964277,4833217762395335503453115127414,4971874301383395579727426819704,4734189810298395324043813131897,4595523598870706597417238140538,3406956073380423191238183491195,3090043418600422826861503714940,3644650234838908665829293299325,3644650234838908665829292250750,3307908780684086572791647114879,3307908780684086572792722691712,4555904683533591429792578016897,4555904683533645479586786842242,3248480404358026903089244673668,3248461060364195340917863093893,3248480403177309174984658392710,3248480404357900795702069696135,4496476307207441694694159095432,4476647504438383016675817690761,3644649025913053013600563107467,281816538773338265745710202053815703181,29856974740725743464459209144702607,305740695368295163999969028906449016464,29856964829951874714095794441852561,3307929330356966659838521579154,41216391921713714539212265485670035,4753981135186490356633856153236,26936277996459205673996728802875029,4753981135186526394226968139414,3723877190198438993646546851479,30506011848043778176238358955202200,40891843652658051479112226904381081,40891873368057206489992163032307354,40891873368057206489992155247580827,29856964829951874786206165306414749,4660951425966334592555543819609332980510180872074061651053554148731726507525576119302203117239751915816425118,16414829489969283978913743081716961672618579615,181245115454917082018488752111769658049384592709280,30506011848043777960030392737830561,26611551472501989533895802172479138,26611551472501989515868194491078307,30506011848043778176203183173146277,29856964820279139505146324918507175,38944771949623418457329287430149800,111284858844589508919746080624645599087957978306821852256710256459424215440703579039465463838220555945,2308633109533045621389528261846635585476266,2896563935180329289225474785376220488996523,353584789282056866021444330250694629038,30506011848044368562120710208263855,29856974740727514964384231824332466,312791155337428346418455315874419780199742576848795120366528386665909254623061782587405017307878590558936098778191542,666203901970271741981024485576624438436300197007516116158344266133395425851714891428781837082670972959676529759557306,1227449572301947650760616337240332209105001946075197190071983837387734815456360961904269918962305242568380,265862395022569459069324686621476656830,265862395022569459364706811967606888127,37321812696675042520708286523020993,29856974740725743986936147869996739,30830530399283615249872336041449157,265863855375867962913309200399693518534,37321812696675042628810070742701768,372203474579307724337596985681841821386,3479275619725248328983523385117586881175983820,244591987919657472651178308204752180941,38944762012251852933385782236813007,253903155390880393487528392234463106769,29856974733472188510733840984479442,29856974733472188510733840178255572,38944762046103104066194100110497493,353584951541336113086410922290035365591,38944762012252443301271329315493592,26611719851690145441419647567271641,38944762012252443301271329313920730,26611719851689850257485671195481819,312791155337428342590766502680404825628201756797509217654548501238153776756996080541136546043002415063446030739969756,149835152877050173871469752490730783915568776931299366106430322649657595919704278977238284732996327133,1017796326450756385323303527610906519970856638473639648,4282233127266247505560042566729314347337979617,40242836246231324721562065900443364,4575694797429831498292829460198,10986125390056506204159271931894597133396866912175551682283,3644650234838800511252675729134,4660951426513147273742343889525376403327844276148638202622372994840618934324490988891921880841837844227495665,372204367015233805325378681560091399923,38944762046106646003185838929745652,281815159004980933183323050757386934007,26936109645077081523396694264649464,26611383109028836191610010159290107,8141604095638547892120304075643675190909192072249525737217,153389435296662488463916748496659810371006489851537145207103761239939403136153576093897383215842793219,22068687921332918247471179847046916,41216362206317068501699146976499461,265862475865002155865607695309296113414,2918337352985941592883281858904180409833223,26611551471292768548348385963546376,34887626399937359663633959152490249,204715715834739065411426189423200573194,3288099320875715681430851163915,41216391921715633288841700593538829,37322139533397595678552304642299664,34238985495089327422093531833014033,37159860451945310204367207345002259,1377018815630430556330556092219878704823060078260229908,151202184571879476539544246269542189005653320420643932770677990633529450136954200170673870038819739414,150928778231281600049197793029181342048819106218474057224621595630898042558517965308222965503840818970,281815159004974888111430989679873496859,38944732330706457938591391767598876,41964343434077515671583358318487119015909215471751606002810431728223852317,32453905642403350847595833979311902,253903155390880391863926667978708064031,372203474559489802933572223882201470753,27748455804794756830026510030837540,38182514124075464245504827888445578792079617709530757948333874203197431091055436453120043958123595530987408791335,29856974740725743986881163159967530,5031294214637899650934769096492,1644359384108484352579628945579573525255981,196210475538831934647383962920441103879534943508275,1644360053834124851057981014944960557258548,40891873368057206490011954241607479,269408099156990343750078204944663368059641247310124856,568963797081648129130108214593075761598973184111781369419427621134283362507105441051014506963564057139003,353595011675925481313622101479824365372,4991683760158820825363172202301,29856826164950110498593756398720830,29856826164950110480508988338771776,16414829489969283978913743081716961676645406530,16414992826172372786782687032019830715854657350,3248592836820578435619356940103,297767842749079284194486322639906281289,297767842749079285079930038177964758859,30506011845625926573037906215737165,29856905399157254167244872430819150,41216391921714895419063365491627855,30830530399284353209722672281720656,2439314162932590049890596039126923661973329,41216391921713714629284258033080146,41216391921714895220887385137387348,1677031148742631301095789977472634523883350,40242836246231619437187652528805720,34401432955729326045929113350575962,2308629781919647840567095672794138992187227,337644682622688423272516633379289798492,3248480404210543035688134416223,180786690857339584945564070951157765984,297767842709465202494686367860962367330,22068687851214777970012093631698787,5716005690453829319751669583890992020991286702870328944601574228399973,3248480403915305045320213469031,40242836246230734317731287641003881,348928272010818129802198241841128773483,38944762012251852897356984680978284,200727545010089187232423986059018803054,341258444614200919313745958197302217302307576102360944,7405832655303098032860191580090586048660726147649689098097,40242836246231324307301269463537522,40891873363221060687834253123819379,5546278478431076291372985554804,3049094187148236516265884678856758157973365,253903155380974455616898176337311635318,30830520495764334128664042811561847,40891843652659379770786331343198072,40242806545342526317200218160273274,40242836260739172444787531461334907,26611393006504373730557868005103484,27098557110553226165562958680627069,40891873363220617767842298336122751,11330096293040006539402480719477573655202961280,38944762012252443247225932884711297,3248480404358008888690196354947,88431287059663199562113333663126607758584455468932,312791155337428346418889192312676551532327298260733664746054122161244442682493389644773240231852400337774310779852680,36348613544293647046386061483710347,18323798731626949533368895893064377236691496057760787853924473809844863559877587830502413749000077,446096283949101959950210960,2991152096374000095274051377041,4446986516095056019600655914900,26611551472501694385977413647636374,11683460271360928952060639893886873,147926214592162241230658282660524420716235321038431338287618955167354659627090061244084182057044481948,138253991962742876746046859520825104286,150108559209487970577357995155983378322976735705197326552465105330324473637354512209062113450308212640,147921308484704958652985492928865756957623566274304114116039334723914520638155136285838600273285158818,2337505251030925999026462627749,265862476172049973448723401007897778086,26449272401930184010181749831210919,236968727547448260767086522290024252662352056466834517009813837740,37484250253796350409202511431047085,289791500574969112473386983034631886769,446104400660633770826766258,29856974740725743914823576639248308,180791640716103037802978328794078910390,40242836255903469112283620210808760,252563623901301425182015823323668027321,249905249059174629048298761330619094971,337644682622696886934710375181049501628,362234832558000212017263669949102102462,3644641772358171363418626856896,297767842154864437379381268491500787649,297762730957922875883280852911151650755,30505982130228099601562316544186311,29856826164950110480566163481204681,40891873363220765341772897511544778,40891873368057206489989958640244685,676054403519370361784227752954966931533223187489689754253930567685740616430642457067891801925060783982442746992990161,82526172304610640433610295790877352403745930564452090836691053652513696411869084173468232424408039182054225156054,297767599320549959117363138262976174040,220660610212471451839665719424819173337,30506001942105612253966901412796378,204715715923878005484186006542571313115,200727545634048443732645679314963470301,200727463880430218673145489740817438687,29856964834787577434037588602558432,3644650234838908665820970751970,29856964829951874155576872342689764,353584951521513355536728045205090015206,5538028350322456928287743489844228281815741864941689611707912171741451820764106118714620279957545156273429174717579335660,297767842154853557047076794422966360045,99641144941283182781436525159094406675743982291002677165037557,180786690857339584946068513695331817462,4277164151737055035638244870320376719209878960366750191123209216654951190100804502021003567573613435598949210071174289403,10794834846150292915268020629002363708123715580,30506011845625926320801133582129150,1481023850745019859579198222448580572223487]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 811062867459814253179330455651264817395784241811971238950452706374477649597517353755412877938421755566345229930913729548563525111379102945987469638106063683978076103987998389086345822613195497561512735373651442979376564411882976828157594192290742444325529981822006969636552613364686554515297772769951598014107401947226096977358262326229694797302399941212033160458926819855296017174065744386342768506854671791119283411908755244574615474924885274784872980461043040301109322074632490132695436467498364521004326686451419613421489952790463086908626849752011747413343288475173047932951652022821301684572592202712811597960026014390511487121784838040818348483363474247355651126783990746964831370647063936967152380165571744187248338302383338331930713591782388877835256452466100760554295073859247038826121961211251607546758881939485014767836361467561710866598799869468783061697794825153586069284699144444931505128268869466908791837207837168466415134464200367944398255348319247993429341946557999309859566662709924977179716949030885514154140961764995762099643406523495387075774162432191802285208305882784568319684542672290488205247338602147082396977103422445804625475338269766562157830726168541315887595693454984161861241566518355461133077136506261887193752648826354021979065078243891184045142414097782893942404878686423396893032922464612066347268490587879985169245246414936520816882998435998901801754298028474604065546032526427472232675491035789137346517755470101206428013332601415341549108900177663498679963546822230688693788614948766037731331475982446453673781805836361300578304167918697117117776593688782906799539750959114517033088009553083853238900929427470233209917777937448141504815457687025154602127214346739105859810878464577127385769861353257672111117336869460590839683377102656049741245425943511130350390440511617546438270812479327771617550301028975527637271349349855546900608829764038973532889059566408524697061089513231921366711303891457362484591977428067169784750269773673104283583353297094540616896147922603087796083631605439850763324922661001012476334871955087419776312054337968225735124615511234838883093203400028032595810295273870494464219018115202171200048110488172541974715431159451130364522766351243918109965426150818940878099534034445306307830109502476867556478675093620011914923132568735304964716522470876493551330468619031844719253171087841827375412937621606764599295008325688785585845846912713540444574845031013372924453553702233863422961989097370850511492460469299208382469001115949253186300117633914551943162769317333342259906265925793833604835621639191600095429819824324983720466499083662781299392834677202227582843273214929651226383744488470297358346106544282416121796880896843422721550652654159799744779255046826585193716541728771576929739852126483113038757444894911247985013820754592871042456874465901367914392636973837978647436653713208056744868673469996763883621241568362288449229042032718278447383274617471457427860602701788449654844411981634823243914982048667528865195517754260219554347813713554200252284372070259153351147546928528657075395155011703322862571178092888593802793324003542907832185901075471139301814227650604314629083153077404707589579005323866974513364321626959205909013452840410369787885342572143288840766847104857084987999000340699796763831906348608984359383199439575366687557040287220366874782277957974086752139305310950874520911385963908558882728580380878406801198877863520754937962798147844496548454087289866332753087254353651321927223324373533364092843162274554390380442972000296453887414433719197812670259867797038456939080317492911523944433558753302698357376024665891497889828353736136389003264394046300937955390550665606203581275037337554463570503193249307017995420551612200562344830519480974343196095309278802224650437544861377766994962823355731319795611204777757489851747742373752579708810539151512720929342894917982400984813291631278552478545827836376648673399186780184167599229958323096553458665321549718453690736352819409302729263690151572530862231582058630936570705983114491621503107287561089814283206822810312384925536927168879322949125264230029896093928626377048066154872046210386052872227881577312668610966548704050693194776364776925566491291262294214732142583005732706302391863914744839278390)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [904032306555553959089378854991524403604803207920097283,1644360053834293268931615558167771929417733,22068687852419423748623281525495815,281816538773349146078086733716388059144,329668746621658110463587248389175547915,2308629782974481707271758689410057663420430,3723877189608053087101741963280,38182514079275920993410306087267853459602575985022911954390678381300211423941968948942652867992155577387829499924,30830530399283615249872344632399895,29856964829951874786206165037914136,3763488853013491957046961412121,297767842749079284194486307246743492634,26936109645077081469344695127152668,353584464743682867896637870471059150877,3723878398533908730527935535137,27098388727737259745465289083918371,289791500624483086086589599843102627877,30506011848043778176200975827376166,353584951580955029456525739244800514088,206045106139284562441307294615890335787,252563705030939839788697532302248220716,22124778546456907211651537655579851570307045426,29856974740725743986942751649830963,35375028196935940409237765856303159,30505942512518736502702754286442556,40242836246231619959664587495086144,26611551472501694331934220267067457,109097608119806496995373578397527977722604808875928639820284485853014262441504203116241950661197502530,3288119872614595078127415236679,350936555684355638941192705867319154762,522114764616317325574934031907168008490913108963509550367439345571784416324693424968531870181263296676649688107653198,27098557110553226165562959485933647,26936099727048771907200412662765649,41216391921714895004714603023603795,354245183993957794326849152608494524503,180789044280397931634582743388680099929,4555904683533627465186666747997,29856826167367962083766625080088671,18724296300862120173817962462971168258179503155702660248289544111311529758461457933631719140300897,36348583901434320983109773805230184,3307908780684068547398826661995,40891873368057206742191543141800045,30830520495764333570149508827224177,2308629782568744379888528690664498496018551,353583896776796470836774495817057769593,38182550829012299155496851495544462527755637914303419315156663362504102018525547850922867689759257110580302518394,281816538684202956582497904731738085499,227315350279731086245170045999448266877,34401432877147376757435356195068031,354245183993957793293813470082250152065,170161630516349590461506159492251129995,4912455596463262281318677256332,26611551472500956462171267321206925,162184233775764140360870569237741705364,30506011840789780320504644432992405,29856964820279139865504664390113430,36348583901434320983144962203850904,337644682622688420911333418336500750489,297767842154862019085020181464122136731,29856964829951874587979611712690333,24989711445502495691963888894613663,29857420400348812579478538015905952,30506011848043777960030392468412577,38944762012252738467188707616102562,6686856692378442323429352191944153161920872025878539793498615704393894,40242836246231324739686423089125543,3723877190198438969444136556712,206045106109543777467506034965490145449,30506011845625926320768148233296042,265862475865002155865823887885035116716,3723874771756359746468746926253,1484768762309598666152902183735459308652859624858589361,40891873363218994328232227411499187,297766625527204496884829701559185053883,25151990531790484444603100012157116,4660951425692861457539050410079505012837519495873604251883819469026535229265603220290524938658893630825633981,297767842154864438560044946779058641087,36348613544294975482225925896018113,26286993318060046896767398479763650,289791500822568000662839593871653607620,38944762012252443193167331306805449,30506011848043778176238367545792714,40891873363218994328232227413596373,4991683760158820860555331115223,38944762031595994230822947792099544,2308629781919647840565619933301245562067164,281815158975264327168581900466495166697,29856974723800044570442618959861994,4912455596463658604682418624749,289792230989302851790598324310127548654,2177923469780758495919401224712934495099121,271180036964461581656105927390750480628,30506011840787713942842035893082358,27748455833809861944499745350949112,281811021314183953288591506789509634297,287048352722268423352263229875518600589096739014952150801903383807429311701119984704341057797950260309742767994251574865530788094,30505942512520360158487805540702463,34401264523347253393620483181910273,5387822154583283352093532559618,281815158975264327168581929058360891652,40242836246231324739686415571917062,4991680133381109799686920509704,13732644744760477662861209559583293774399115210816079599881,119857585710319015125355296985217002404918193133834,271180036964461581656322212317681588491,271180767418438420582623331999615293708,4660951429794490656987739275959166114840181867498353692139601053368107552249720985742527691474665870996347152,38944762012251852807282781030684947,265862394705648344612942549387177367831,2943916169519694873247561717574021342166096153,265862475835275876673440246468148992283,33103002145452433817909320525551901,4912451970867007552095396337951,4753995645838190659735691204896,2308641080357651632479820136886931633215777,91719264188650134461697738521976917740179533764898,4753999269073820598275452967204,30506011848043777960030401059363109,3248491284690277327364642052393,38944762046103104066176495039060267,204715715884220399208234942742804601132,40567305290751988882081101416896813,42269383506330724808859309045881134,1211771359106703021286532123470258023039117558953630151630183147687116094756352052923879370415054531402031,343615741572949244039632369337932781876,297766625527204496884775658363656608053,297767274722806825130981431734324697398,271180037271470711399096540311254210872,1236408551270658867602846106362605986217488528064135788211583793791589982941081605685793428935391671032122,271182714648602611815201425556213864763,3049098175319061122623029178705868187834684,24309178997251255822705718412284461816783935807,22068687892318255800852101250423104,4753995645838190642141626112323,271182714549567408672370972777689913674,367551906770712188408509281501363378507,4536115777825355249546074102092,54455112777958980426061,1426203646406363384273394833743,21905774902143333542426947486849360,32291636405231357677767748917238097,23853123972656866553195402505591122,36835133924361464071286379633547603,36672844918835944825018471076174164,36672854840491326993900825301064021,37321862227575093261714969347922264,3644649025912980896623501023577,3644649027684030461684249827674,36347989618887069755918813199604059,3644649027684030448490648082780,36348613544293647046421249882331485,3644632100508784434046025898334,5159836853209985630387390552415,41216362206318249093302270859581792,32453915507237153225034192329906530,5268813058533514346204580944227,5308427139790646515001352919396,5199430377267353556949168986469,5239044458524485725745940961638,5149973232908904978650550704487,5437272044353652465894066198888,32453905642403350847595833983244649,5546266388730122256313482353002,5229169955971864506967905409387,5427395123654208079483262867820,5397655544949697129464526444909,5556111869978225804651614345582,5516497788721093635854842370415,5159874335076400882013458012528,5120262671966055852052971723121,5437269626206829298261298420082,5476883707463961467058070395251,5556143305886674766909057472884,5397684562711358952885683886453,5159816296010221388152397011318,5318272621038750063339484911991,5278658539781617894542712936824,4991680133381109799695511460217,4991680133381109777699910097274,32453905642403350847580440816523643,297767842154864436936659410722471549308,29856974740725743968868964479965565,29856974740725743986867969558223230,3723877189607998975727633209727,3723877190198438934259764468096,265863855375866753692341680591165987201,20446610168748161147707222080231810,15577564092362419610404890259659139,15578039514540277747539672810264964,15578059323998757988886524611205509,17850422154415481065726518270892422,568963797181780673064250963076828174234355989334680688360835301777974422193644337470334637097546204912007,30506011848043777959997407119579528,180786690887050145741343654714395564425,204715715923878000761675388690687990154,180786690877146625427060645501893745035,38182514079275921193712059608481024356973547150968464934821059834136016892750747334161180171591384215567722944909,1341088528850547207576482719795803471126791082954987919,1256566253950348743038540199602955192206286715302809614979991561066504837272449180770256188592858243602833,1484759985806680734566151157740958848232116842340293010,168093117077052328071880808247320090990790454647187,204621648525601571337586618223614160771671452457364,82974010018363872636737229159102623170338163936882521610569791360962796871792660911813608062243745317567527983509,81323718502230437253543028024490287895056065937610978407592426255572417394704069336183852859685311990603830598038,1341079759528382104999911124495221279551628607582902679,993848156205877428237179536917616913653569662451259800,4660951431161555694031351060601266942392531458682953679469482509735185017549561524375443070962520586592000409,41657524977319448158416254658033963592196535982490,32886730854124797821054468377034102546341315058075,10293790752360689474377300957533746487546399437439640334800054609001770646471324061251194199107927686530013597,122047519106602082881585457265569086092315010898334,904032306555553959089378686600246694100966922827078047,904032306555553959086863776766251526758219632680901024,217345676105698300736647120192591037940505056315085249492961919998475350602014046852553121,211377797268780861030782533214829187859299582505517076883676352275757436637863646346156450,55635704398676391729571,330041766593454182076881316,27422946905149825990960749471701413,26773830569670458128924066040617382,26773830569670458164952863059581351,3644641772358171295239509678504,4660951425692861416798330883389783287468578767739373708584135817772932128306696994836056680393662768528038313,1229735796222249275946770545704325213776533943443996505984591998356378997701106046495003540104708916582826,10794834846150292915268020629002363706244438443,10073995642652665999296721115037297076498978606484202327326740795407311201426044735168266822249308515513997740,4753999269073820613670762748334,26611363294734209913816903898601905,2901980535530763554595362145580479464708530,38944762041267400859782167568882100,44542112798441774127815972010236342,21905774932368840270103697900542391,244588337076039802588686061849445571000,40242836246231619833440647257561530,297767842471780716280275107762575251899,26936159162678652884555691091958205,33103021952493062383989320865028543,26611551472500956498200064340236736,265865153430275555696502343447651555778,244588255886965757657746647278043044291,5031294213900246060768500816325,2510072292218101636906057681784035551386058,37402674907395443577681513712720333,92607210585213614858248566518765638554134282065733083066538454,6204293313638109963656223618689133277443184455109620177367,2510090904006389130240042992468003401406941,122050105807928846778535973530233553192811432614367,198000182938369017288335991064970835310323857897001606066990497269594554054232139054626308254398111465116847226473410917371378762099397335551]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1094870223207916050431765087643293655944597382343617822941898238096403928997396014981156531512480670514874891722355364704162841161898588735454463828022508705316656539063079578913586737700853132348237092100271788612348117130732810728569763806717797564996357459254767255076256066269412021638084285202216377325146280753686120380188193075336061743987467259524092881750954568391039682552756400551639331449091221011826535034882624405459058650668157406307819787714952629875108754056906457745110756268699408445480187124636568557658290579037593043685016432020018825842877755884346797351233146780296146180949793445996938379045704363812641326306387294514131720923816197638909693187767271329446138718747404999885598549300847579918663086375586405843806572191910819676852221112605925097175646015434749002558746419921119321057403132058393251799310665770406924448084439171301774196956640963306639297624810415773050772107337669546936735834440265148741320659794075707970591023479332595653031786435319317419403081637728511380182684604245430488589291842512843442053470062428817529586567578135429792398424139485600147775958611059119051101097474499359022049960350678043627888446825299652653955299315194200174510719699538850089754941814548915882524592762034473068001854171313682052397721016548397260693602723482589157984527737275719406953784280155675875031704084525551926068355577326274584174252996408755287675703863528417863511765900517395319674803271705402723574272831439371304074428535344450233937898652618358186582147248151426163162090589163594739309733945657388104311232266763667063611216947963021017077926103709020587094564680249834495132339299483022320450974509142861414641906617491845673845740966021192382327819498968199039841762605480100866843270397547197979766075623418973239740907520413774451829271063902097017904696136527822960812364725224726428844172687924612462085601124877862388367669904540693014835692143863869182458743473155715502283634258744976443163859340058684795769898405191933179802018939511149043293976573501749410781298306487471479049450925389037999361791550934983261096154993078904004247421412974277370462030481818603251095561654665510733571882890960371102562149406490616655213106556680853420218509419736127503093054761969454738872045747101086382113355909124906478887257258887096214690132121308056905718192668046924228163845065161736771319096610066994660504634216641951668863437401780785166217416836369158241539024158614630822679259168549891190966517189535340964443044804775777483070248249217005491266691516717744080649680047097579271916648140536863490422284654933969408630380213838621221628963098638264862208742085807522445091347621054330267204964556608264323509216682629123968127392271930785789482981382577013500687068319024978490070254298368443132145626901803643361950433702936298623437304399473052864370155133341827005943324446121719491739127932700665669029873636760532912699171684777657771376510027176004221442183335948498731777989381335754235579114522738123860347511346003441124777327683295102620477317755921986522560393118058396012184932068577993419684883180905375060595559299775089866666564530642541224945618097709436405104157488414327190294769262070835898588659035383117181290187863545740264100132879044066755991998501771993941443774223835769795374785476475005387012558194857566255390660322987429676623922188509055517546683594538488173149909265766617225819099245630283356125086504194225198546764954903930318634947026772245693704501481897265058515392310635433638912140326748236352335257717925528608420331005891597238237289752579258155736808901602846670193913581003363756396291584976753777331365753879077460302172215042659360584028117692052877155204615620841533544126866721856714232988275433909475140427571186486223927086374334412188559973181776656818655345136068279295205709287946906884981778479379248690317423395956507183402166395530193217449854875749730673786156118328095747172364674686339938065972791515942819384118346658202251720273494194423146695548785415413564641)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [364890529676327156737889051153925380824,999834466600130817667909504981141722675341968474741466,281815159450642974103518793608595774171,26611551490636024402067829469485788,84332000103642937515566462986287502417993070697178341415512220601738083740347405381286621980297657475510359890670,200727545010089186199406317931283913455,102823140080,43242770778445114142980012639427313,40242836246231324613532849448196851,244591987919674398055284646012853328628,244591987919674398055284643804702350069,751370059176798528763287644491657109866878393011051256,41948588736767976602444545603508986,194750936535881156862761511874672274102826211318528,30506011848043777960028198278011649,180786690887057399443330880924664699650,3723878398533908756912188168964,2703749302401941072917420940043,23059569502703561583224357057891538744301951757,6848247753448507633752800306293046323415559167092407215972166332226318,6155175628444585736297622890202019331425660090687956622095,44708025662974917852116382699240108276330071938823156346502889677335331271193428593446952404530961781360778715490622397553426,44708025662974917852116382699240108276330618314449094832804085775996625385885921770370435818771313853601017782320836362443539,229281433779533180148376294148114738102920023286731706679864346992558331035102516739644183,751364210850753910495373434402641923835337911760755481,44174560463046645747324082171035703115570220089998767601821134626123946778,40891873368057206489985558176897819,40242806545342526425350395924060956,6155175629905641358724555195824031206005093636723453631261,297767599241321794979659177408933665567,2896563935017990779398043879188531699063584,5457512813435818803249872285674826978316810738103776242571402286120703478820428518851498664039594799034546310709577784099,6470808499706615053865293611656158146938936770331922246808282517117732,6470808500108398604790637624666150111976173625988734523393004059138853,751364212456614469762893419192352432022614384506739494,751364212991897688742077194774194638490801960146869031,757360023637464568587994266963529763747565132035037992,751364212991865021634852784681702154528488510398569257,751364212991843243563369844620040498553612877233036074,751364212456429353495534283655600389257087164412762923,751370059712103525813954360135160972309941601816714028,757360024172704231424212162422048658266001441344101165,6155175632829179981942214419091022570350428081238958316334,756982519566535922513192364253556302711546945739557392075751594799,6155205565844124985851195250677607782153825374397095385904,4595523598870706588606110538545,751364210850753910495048836620820982844217162196228914,751364210850753913154478463079790523096518344362597171,6201200802498724723645316986988269894318150382143269250371682859129652,6201200802498724723647509507053208631062933607820962946681504829709109,36672844918835354475021980060261174,6155187606912273039991411506865989300603389309186330762039,835967140690069836944194419271138235403033017882355801455001508664,5392402403488541666776814859397475434398346496709472344724072225577785,92405092720524039183579560135488466135714479388737286666885947,6201200802498724702695422034277384395694907846000329576894055893605180,4660951425692861376051642931457869076020284972159471252221827085950373630048011665614107775410099653702130493,5392402400274224225530837541918583817941299439730042161687876687272766,756982519566535922512924717199548840088740609222329579379640146751,756982921938580098037469549098081008451829998734300978788653505344,789893013085076060820651987397786842701672949349335440717296081729,835967743340882277683962698352742930500893663479526632611886046018,835967140690069830001526451287173992655210282311436491954635316035,150928778231281600049197775840851262792157521929219611587295360731782542437794842396000953412495153988,5392402400274224225530837541918583817941210303204574306014860621126469,816221688603958011932357110475899604675677426623107782976053091142,6686488073043624051708802951203243142655191805611222971164211189029703,658252246127224636905619817124080429012903917635382193132879223624,3383861691405317711300194633106605738130725941115296411462372873902921,30039783944812540585014695166608759106967517577251374943686935193325935434,738882371808118673513491130815331918911978294145538513953260739403,6201200802498724723647143864034933522965904988184164604146252774808396,816221688603958009373926412875154524651118268097803438655664462669,228796495057322189252728063272167047273145044916830289653367577781312825422254553175595854,6470808500108398604788443454139166363597221296132761843569806124948303,4039055159711632225811730824777015770925243908863636595394165698814205330225273680,44174560463046444880068549797251260370309164311640465434392759527116544849,102046770103766462917952642106974266720370201940814546561571667,6470800270174567387285253642755624595252519802075253943108562415164244,6470808500108398652682219402768058846072022148373151994424240062765909,229281433779533180148376294148114738102920023286731706679864346992558331035102516739644337,40242766921589124758391021220961202,42594327971820173748910929312258996,229281433779533180148376294148114738102914907584942576441072960253001422416024118170327989,789893013085076060820964197830565703438957384644116309661799848886,789893615735888501560420266479391537799533594946506271874180619191,45617381099068037539698900657379861231711963870747841761587727366854496698041068607267900900885954533761269266315563177155512,153389435296662488464094608765225022118659114511619407179259950605313986360738878779586075693322673082,13070501855125118072162698931400227525673143473902230543291,297767842471780714951839303084682517436,2052702877929124645903210152585007542148033,281815159004974887521045105129060309955,30506001937268728167679700815879108,10073614885225475727121369046294867715663187849144216113831233368458343030990118199599979197268756573310229446,1481004571746467187767210688394810408147911,15386816557235698170092928935435253571963988895972130919018601737747154007373748166317357163682766,281811021304280432974074240026029595599,37404417928172893946162361158900690,15387285077003681827623542831847549105850511621338765800906217817324454394175571907181033397230564,60628323753796354079274441605461381240294295133214149743610789952308550629,289791500624483086086391430460355517420,1878273505521935811778921989175708886775493624164798348148069546902015347141001566552211397615,61753921857423146676289144620599605469319838024930873087657654148122383676963397888070304565641449524899602216082009429749700687733521553467054547389785706871397375]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2600395866555853458477442636881227907763810781154904323361963037407378299040023245928677729502353536543562953303716486976703674877551739217666756352350793563125929442530043388540175626901537867832951394061444080909528619820954376199166575786332531121958210555915104717505926733412334199765032785917762033551958373492652139032160274715806122888796067519814899576764761239089226187105219681925040664882723532930333352242823663536122026086793290825815448992480710311216025238944736489094141754745876302363569343172817431217086356784820118900637234223318686870620434476087876292620347161133199436523109760819966885566149000781982814549903435897919283190163993182021944619433364824757533924286431261075401066847298051700761519178767434492233294190123710095406942627514347262593923347410442115164949822492943196200790293817434786650741194367434143582074387790205293187515535742542523341934116624914838530642689468942007721198976203569328803516293965624203097259213062031677386163978164285810367120479974227308889456627436787314307131301206394361386373002397335415922917263934560949554067182838594048918670257951143159207414814815652791757098105263464336655036199537968507084167771964136881652619001361053187463224370313858885690849747669991417065873652601863751350967294800427331423692416910835701279108631671358050509461693004777548581502296435967256047257447905097447123002281415306975582330968955723935605681702998909750145872231126009084541411145066901625395439498058848094902440241085905596195458923640373877928897898383820178824370082121822144370193344312629902990593372388650066664379714422323806768585566626242753292070514623751838534382267377700911580839070382926894309802564359918364911202375699112026347840989492552471949620219940888803080999001719063969757329200632697974499648730083809347769107810635661585543487394415447984368781786062166001352094343999545871018403703973905337237063737510395990883671300016105048460518822880623249420942343461063064938466555027268543889431945695320493277077467422074625953488275202970868514968058823419281493929163494299642365093218785849607863534301923534921772707432092190181117725248031073352084021860589957101962609712126008335674531171599084339478654332263282165219666120785004708678489721209078196713415786174609999074243575701922954903228523869407259443148491706547695038199758731499062858416073095532874550631407427155804323617861952716650628450163413392808147787686972994894442551578891403184995718181572155381562538277526800278474652829008947807212412231028935016624979969853647200748819884123772782109216578435173421824023615388164509399585736675110080207251402420840822763980812451094151495280898762364994366875754501581766935479867678457952205815021751140645682764497955058052704230402340945697960286331756316828245276883499790588407183171578882888666083438077315042939182229902178748949996538446513261125105213700419897769383556982608800655089594787856302444484708198118373198082959562095048333405166942288490032903933712292325669140079361343968061272525175561957148075322989100549604824643216692625595481732113007143935979829360309509642972541751543228389038449922395839118110776869832651258703271488457877658268606239507644142903934278663930116)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [30506011848043777960030401059265715,30830500683885788332490530710002869,253903155390880393487528392232583798024,1595471651057511637145781069908116348316134054427729185,271179955834848555524960163888471219492,1878330697876426004348577005840765271710267531901704809680933412553827884367910156510395735382,68035645737589276679511,99752125782009489842670684273282452564096319593820,30830530399284353119635293014465885,1287202231928277182200142455520274339261030427176410464,4912451969686127687807693790562,297766625527204495851613866253631888741,29856905399157844156814854253354345,29856964829951874786137994779204983,353584464634741726735062828236680895866,15386816557235698170064884544809827815744257148307832620494987813008958332612256726327985690484121,38944762046103104012139896580644250,37403150329563265226788131053378975,2510082928638216345500455014775739830508966,37404487252815093999532950056246695,9961763012210336417852214981275812783911765739187764505335713321712566902556398425193672166119629947965982079211326933761321022690443352119189700117044564777168510557854446628439979792747368569478655]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 13817451461073181046382751599794293361984546319558349502551849794078201382175943616167995547030249831620453842488530417514697093528965220169921818430651235518274612703923522567332700791081780226478718610312173556318176136251631782974250628463518028498053921743715768270134520816009855266015240170327949910024024793760116204336000050522054561139277935185771810974715898749528340444602364503419425995253490710496966170139683715639492769351090110898643532516332148077693982272026617277994873463814932112396937388560503934055366236575537924131643120769963611730366514025677231988982972200590372937458650685836726619710726007066003405511499099910671863355274704274986970893603403256947013146624719913726365523126285131731056883734677331821549962316598452770265017634516710253878816398260710342833685092085217633707322385686957074404637336081329326012080460574624961235109291371143219377790508996283814259117175857934785486015511065964395804003003156251022478218486522783984696116709826512998574082785271283002865803385035212010228128998966475675009825752370630399299743111404159970862252917074464598336157901436920505208011854590946046686813980128939550508553500112375842469440224656388151660135456436377427126604365830243774782814751688186717172760589275985339486216580315547614834341601483553636189622821605374677019654301918304082875517310288432969918622077299234105813973619220942895798749124759635703254182179643963783653108334164197621664604237200629740633210506982090839257268560306243503100236784411956936488396940186122240641188374192306705170411726425573187576070374633872994493329490401065923960433074908404610384194652878846546495270791078327712080150875700810936598184291101269491444441761762702026865541811215320568365517646520454119547383984939000975913826636758654475168571320313187891166439662539166899045187434946519951717841621952193369513459997228657743439389546476743288583166422593735418279114833041735380143503215409518686309097501677275814413816422573317001600621210356523122356489555977248332443371572655404036320301076932671873584610436984984364190401520638246704748666649416560821495569278164644702807854527852039157335652991878773858811496619693951868502816074702598095815328302827079910130154385715363888099734095495852490915675229587230911604493199481034369106060073250018697944063795476005639218047821133441191609710670627679645138593609689064052152305828949545481314739881469123886419696970320419132683791530323987740267487905792053088749353565626784327562153212415081861358630964397391943513085084560815181152836631046952454309216236724846611165818995962869436326083668573935852538855868906133307754025381335445550958746026026572138005168112552816190149856261786719633305086483115918174671215773914101438106557563049270358581389646747743522788724618969166612992362088726444953277206581283251234884460387895168)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [36348583872420101312393860131855926,40242806535669791468611287131790924,271180036964486970131641859677476363853,89399795278,32454083870705731396463146419363414,33717929834182689786594076234798119776898428738827254699803058779379426365574516611416534021246278577071605719161448086183512,40891873363220765539926882532466267,89998927694591449280243358027237340676704857702038478041390684,102284828253,1547527821621671328104104065539780591699103980951019107,40242766921588977184368063338159716,102046770103768289794933971521173201141426129369962216980651631,297767842471780715985055144992405724784,138253991913213185178547718289151762034,26611551472500808888218682208198260,4660955911744264918537110233965853574464652048998153266985163778184395505276641339862520840263393966025154165,291385510537071221578342009,8029210258143395572575752797456063657709018749,2373964665282911193225364101751031268515455,69453588510943375259495464946949339193641553435553486675009171212177288267257446130551189326524423808,568963797382029457683414850010071847065664548321866739203785606097523550426536999428469142481037766532737,8478221253777267480319780225769524147698882289015790157224790991932655571911901343653248565878403,568963797382029457682989935659487490143819155341487227701396440937777037043441658054900590457661836861060,69453588510943375259495459518422160603604349811470871736188463739472232860472923486798736242530950789,69453655358316969602005700486517232624234923717299893965684392882723985597084657621711127508896816774,568963797382029457683414887063540403006847083864581941983916119143918643431517492054896025013239251312263,68845141137695573680616918974275794010315739644261474292545341152618253182637696462950625294285351648933802253960,556591520038171453317834222028815023420991307662119240071493134876703205532053678560593700754992266094408233205735051,315254232085266466592862871718769011293996809651111900467026669740122550751147577503836647893550915404309933893164688,1486422505706690099261426303436771876249234,16054312505960982570845896788824317439590675979668774851184165999244490300681303303375434199670420,16588309264941210091444652215366705468241352110257938043670926401200045232126463440881174721404566,69453588547611017783619982234078169009928621027503042232676663421697320882534567159836160781401038488,4150220090495968099648013231990912312309105533982186915279384708723109562802413219,269415041646639487052476478322663701749358368716332709,16458891953818143569227199245614054489710501548,109478858558464292942334216784052143757035390787059963424841389,90195552966540070894477472461494925805884392491322611514908335,19472896006714202263328637526122161,6848247753448507561915244951119730834125142555472870924036842024509106,3383843588042260879047186282549976409039168270338077603986992245677749,4068697935218993265989980300361866124398403172482385501104230032350202903255228087,5546274849882225553863759470264,8544983083300313300509380652421347369332606121996878560990850826617680290654861057417980409192133,25151990495518135063633940775214791,19472915811336388335931462571826891,140912934930180958468654495019331002062,40288013329350044786383,3114405128404368115794575498843794367600107594268675481296,12132547385307178685761299984929150615064682195,6470808500108398604788445327608663360537621815668223553566797148364500,40891873363218994328232229829517013,8478221253777267487731379225222576479478295571628759412708617117595313315700854278137076168892119,281815159430835933474880638420690149084,30506011848043778176170189234282206,6470808499706026557619765429441405224072892427415015657833079764328159,44715231907040337174240,30506011848044368562052540487343841,17363545279048421071257150572764900,7346998533642964408627715832908007531321692180305116137311673561554661,3723877190198438969452727541483,10986197222862293321027284874193653306368366917101888478957,33757636863725348249924903767981898068847169353303632607310158097402866874714464624368,190364379786527528689797573576860951731489330011889,38944762041267400859782169448193869,324943386133169427143009555562299091931684444958374555142393333014667826208515694059029624145543984202344906746666568112235159376,4842033775645038840714467039074862491574633550709119101485535470983183444666290705029790946558218582938407785757191282574,29856964834787577560138378168934288,691536856313148264743591718590075642617751,789893615686770821118070021451114653162233671443443166971486969755,16020945856669959273605367893079929381505422741679573657485143871639125971807098967964127892447150,8807608128689141540184822272979789303270936786639153726747099332988067617565647557257845268653551433096994811,36224436227515611660840748862068150488763421155025265720957259320597258239]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3073219858715222461833389305594250125252308102773724283690940138916656770852621695992214959677171214374179100736904149368722195766514035861115452942194426200291356301798891889657337446642915847754426603245711857960489893501862432232283862804711297989999646579688991503614402330888799916388567570688477911639550809011249986147612541598307293501982070562208510938686498849179144939434136244494015037045829201504356336211681369052894284089464168822498236722766321721249286466785104068241923336787948116234454023276988810620688485540631953456875885269756914755833419084337168007337241254525062598098139684609203080936453949131932393645075289999249571924174405216260355558102331206091304571514625985715120931942345391834919158381767606625895238624194989858187042181686415709289463935950874069955921649262126501175220337298840280782672594074597695025043394660724586733289899467531291868490628875807224159437189772204679169843663350887706745598741187156407098099248600764770377537097984411227924297325369115386939571186979479158906679047455923185623278992228151288610964125606370939945967174677939585191390578504535354483994790178708880028154702101705933806066245051816009035241284139084864789729166124637721733829215060890419448159943632254951759674282522423710494363557755164295688717146960239574807390287518724997463920041581921901937452514030799198050890384445068638377326080923280882242287999598909465162793893284059690732247077131125659991537764959916954547928286964352188585126109564830034996116950873856799726922107421610385301971624620117716271695988239770251712716830543783389262720315070902690395724951002404507426330151509985642884022525801732515448787092889501447700962188520568304206410846404131020870898641444852198116597703123804358789785534087118832306642673580677507868418251139514762401348988665991035023380207553043561577533186090379023745005593103506436611697358033295435975964259692882045548284165592670258335245457259884973098239279936595464789581433869038136141869274438849167950707813877673605180105557853189330460279194384082959749410207995648685068932512450119051775698491308504579111824883304977317531445268712481108327117606806312276651443461401287241071821320872419300084513055234671452590146753489305030062811203389469848004027325529102067775586112566338567088097589731266404429043989503155377490418719397377078350526991181604513082741923091015197660382183046976180084371979101103902969623921092006662738480042362819307281885961350591244681803532004259929357322362076698775485706696074368829395410779039050387685535233940295948633770259293621398159336107731835614223078746439607249036488983293085957321568449723056286907260615892065871612294126217426154599091191633835782942336820126870547558956014176112991588974724353306124830353732763781371182628336927395281082469441201730095817601413179075130716520672202012515778730025297062122077218639278645434452536106176283309805479320699772477138683274926682364823145005893087392695234570363212287774985073676440487070854401557725965898917823171624909662661606934884933547334523086555710473444805219621951252)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [394963682029367339549091279941557334003490391063241621345790959632,7405832655303098032871490018054757833580408507662072029253,38944762012252443265240331392655447,89936666719,36672854840491326993900829864468579,49585529621971931913989468432478310113576849125683167144787720613844656250,69453588510943374834536633010890929257057244725254101771023496117214143758344318075764232494138892412,789892611105293869421201072113807440968756109035395174321465237629,167499928754901619193569540782799757726,17363842387075701201752398134714785,8807608129509460633406828563359722232266413912355069860609351645555975201972113034173982676616756187906548222,2619110861150678481145148381863731701752319]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8935658131392526180737449517289753990276447051533439025238361017735234476412439727052201320494317074493950060756934077130341176546208950302176124807385663341294384286873182016364905955990050226716052794339010094822435853370048276100331062355941028462651823129781516851478261493611303257172736666326514281146649426855383163675782346688567782007360798910145622012332999295081061499997228549386243784640755682924172097812557733947793792032198894649511561891143767944042457776052357507887269290946240599290313048797758382069461141790102103588111468761792362474878540533673460689280217270970959255564528465463045924252167321738071166043373904961141917120334891998426306519496403396632817428006848203532417216655825689392504784923852435457586814126456327184328499578327349407950884991323250935968555090485207177617558081278567338128606374360350218347646965872933567905094907454118476057436213751265488295597755913157931702597666099375245158431093156783950274089301638958988597632777968318948162099680118560335751297774403212383542442702893481856676136969555504984780050968640431814408832913693588456639138469814242760312016472449012398783756705186530066080608171821962032790392378303661262378604169238826176729534097916514901306991095058136916000256429934669967157749502218074783563938197763603696983853214748512802148111936468099782609463752503106742989259957834577989912030850167426635831314826042713984665114905599387443060464129692607133618592645293372771334368469234861974199917979257366904187976979458909883918119161045933776911534348772168329830753073921891658435186594419046795802647229723564816076467376756268385161492726992979436010446701272917109646693351770025118539770591926949038701339243751438139366010120523595126216975194400938704788694605580603725908928351463319845052427536993396893197328751631324888102695880183359735463333225686821484384811447468525395692516137324588529085062085991927927939986762011369183382683287439967284970306079634404444596765874609781237869822037363707424492276017520970146145520978294414016710891072941528450955745312999327794978846816794558202824639695867046350701038565236099793064986403421307721376471874999713094855233381084528652280246962196346980818548233463971733333698726124635691274824794997008396627579215453284051768369498760017635577386110248807512418839410033949770403191027844861528879079309205317666332693892674646673226272518397883009999123402522314318360033016639368828275970563461793377571111119468300775320217510070441951594666633305623353803839842325586506712879601024205204652116775538748945238483777902972050531029729282870432457877032517328182337042983031485516259950275663256114730432036357392590988011535348447928076749445496975358363426910279078100408167469246154184440422916476487275755291237870544140726340597660863895932973852263089748732247754701765)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [829419474954409802416448413734490844494884033455875334750359265874,16714488300617575247801397398774437,568963797081648116696480832371690743502451329230242415452982915231132027118196911390358433321152147464876,676051998611765600011770385300410816405903815214250740185713396163272478536572650876015326232667342132468034518459053,904032306555553959090758058844574930838964656335495854,568963797181780673064250963076828174234355989334680727273316395713264619366753008541370035436750161650351,816221688603958011932357203032703407170939488661001004417006609072,791539120244112980342039934840201542329453727273124025400049443509,20122190605559227364356644617626295,18824324433768419273541641257099964,45600675622578395652800,446104105512724192085254853,3383843588042260885033496989057354762001461345143972852497692478579400,754350424071094147654556793114709558174689777284293327,30506001937269170889537469308248784,816221688603981960463561823983843019806267523815738620000685433553,1077386674576034768653267704442246884276980997504487732947360631843953705228175559881262068003080822661842,30506001937267399659799836700091093,244591987909763624186083913830461121238,96623305143576031996645320830859576215973204466453782856114904,3733778292070642788665792176858,14604573000965189430695136105898715,3383843588042260861088254163027841350152289045920391858454891546976990,37930559479656249828064,297767274564311812705121484557294510817,37930559479656249565923,250576191624432616827338372686675485416,4753999269073784573876480516841,45191149905757299415808976963674894,38944762041267400769710189517480742,187581086773360716824097365285864345877686564430478728351545482821251389859909216373839446392677845393388096490399205201658288287325813810155,8220468003505497945739328378945968798803212714923159557725441189622325269583752055863356073513059901727941628,33716416793447202759557066674294768906129205259839661321030595397092562435976387295530788101547704556436760375640833210786815]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 21413961897874311446645766159183197808777385488740540490352114730108734001315893937250452679032211236220132555492561010758815747204970937601739253660982666039480712592227277645966411677646081633005420378506682604239343084915883036280840354926638896704876859747077233198918703548834481831417443704970553864909302109345454715598824450444062284091302297976055901234180559089997425539934227097887775700367199168739525055678716872000365304320982042039668938227431746853044815490909679262929108723549158550154618398230567512710165215542982559189290652211528045776323926927930512559737260152415756299378179396251530533991395101134288387583194519704022469152343135906178587719530146964601399193532504666225000134266248997449141636618816034661191813949333351021650422423608817353544000658996736233948270210867820006605198879918777067075630874242636281484366271480875400791875403920039444814241489914592895361879785530488280717812797564308706708578349994733100862383878473630843242917483048371367564148048269747918007164416925157507041674025627727371398399169084573330591817587297534163355260383495734664873001094314659200406010278840168836397191079759218245656298271450944813826410829740880820763694791843048428073482639192029138157331164563141511240333860737624531012885616457713231913232752585318960337309870257631698375980777089076121947769471177169754338120271963385405424528918819852411922978918042102406236136259858561452725139568439473524289741721166322140727870693057850588520481277772817879862318247590995157980201777859121638104929991928456141243912174393648484862121956976898831769658491866626968125648789507423552837672510330543389743019805809883135970424393461974246460955753808906430987041740104233170427707171652109648677668172443400217918405997114665635995493246163485542569065714704228090605479195869840068362765059861002287541911186763853599605624437972643514972895690693264999856433296527999335696240303072908479289587343661578622872891773439597221378357609480907919998004119591044010404627250658225939362290521332790572333463724042360240316588804519334157037822113721985467178700725395492051370334517293791465436236939763283272992425044196675020473653619334905680059707475543983558348764136648002045167972391024429429633716790829621152565538315363335099555064426878725871992004304429174838753754887423126434494114523510787255338687753252578483699462551464996782815703438817914524640483004722238731859744051117017493491788634881702246253901677520580642029876647588573691731378496462507571976365711178485622877831419627891509509404993782933403807857631007937937352457282111206284537256477301394411657239305725824070293236529152797903386512791097412216853042515852387038155767889339754006187485114362523693109692794130162531009905348530826075078971014946355871464492400949582030614126873164844271093000621983222397704503458026572247160142181837911936047712944330497282544263840)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1121691655155714942023288303593576463770673,227315350279694818322863526147483542588,25151990551138168507694336360227926,6470800271781505422562950981489855529502488186347718710350735790744712,19472915877828194795347680277341407,30506001937269170889504483959416113,9926830973802111150380763064535884588303568302854993397177371813947642734164412157053719532814237949856654669,2836678226773098446245709926353118872806738,346300321367516957086553362896477529431,69453588510943373620175882857872405212701578275176076105100453519425296279074352820212664263690528104,18290423935186788802669647079008067607117375801814653167719420009206366490595619638852763653842281,29856964834787577992538917440103789,22068687843956943137421666868929909,167499441442216961070835467190312412535,33103031856013376666758810840638841,29856945022911246148011396324304250,8478221253777267398791293121216006990808207023300691676701443378912633000107269073595211775583612,69453588510943372952368629767855660611122330718510339894567884037215133856575249620552575668512204160,149553079181921189640297894671730550148,43242770778446442218481327179736453,15578613941691196005921510479275399,19472896063534011311538107340727688,1236408551270658867602846106360797176629281470441801166533840492209047770764254006150184237922590862681481,297767842154860811782640174700135720330,1285062417361721015873109623246424635352459,253903155390880391863800549596955649422,223313554942615740442511707170352888021710530124653422102247487721193264566164447358952850,200723731917054684432660171225414706579,353584464723875827563219733036420638101,330047521977629370054976919,8478221253777267287619126325423877589441110629293954602673381912484534818135987152312978884371866,2416733410593332912086616515995,36348465030176330060011453984810396,3763488853013203693685460870557,34400759436557670040780546606638494,4912455596463820780448492332447,2009142084206316353665429595411869469877665,3644649027684030463883810874786,99636313967584731758747347027791577578165396558875981155575203,150108559209498912053054019548017921584208734531617768817134592982415938810177729702163691987595240869,3248457433439234608620227503526,29856964834787577992552119096747431,297767842471780716280275101165505488296,29856974723800044570442618154558889,30830530399284352705286530546443690,4991675295168948019971099370923,1229689317044145828315423155602288055230379744265963063113111457566403629316978242917946676295451055564205,23773307682602680281098817367513705334549095854,1481023850745505210664221135494759848355247,10794834846150292915297037800674564365531325872,999834471996911155712320305232785544656245452922004913,1547544265968238615454733195350015801673767667168814514,63734712477577798532096439441792969786488416621522161910087789785924322228425501230889190431683450241325587834292,203420625486224274756296417244480054417692284092759513404628928645466884685663112337630647,2060145019191591904061881329080,2060145019929749903983484872121,12162635985294587764081050043217490793349370841454796514746,13044982218795997301297977028477754730027927326568634983868,69453588510943375259488048823937855449913874248051593388185288310165503691109208910636651273110267326,29937599234316129165530361137046975,220660610093621954070521570096199378368,26611719850481367213785215750383042,680633860837907818989672339316824378451396,36663613475681846271812945831373013539505639246025000904132392460279195078,2535573241235889011043306939848,980554908393378670689491461579,170161630516370148104082338084549240269,140912772126152476445967750501308442063,43243127347495326209808013375743441,697774284307127220167250929271713789518021954940427626466086495699,18912295178802991661134153389917943072250144212,271179956122050645967460099145922782678,20527908200861723461599677814285784,1829384642089908145708700148536981108951456301481210734207472691038218878166918730824968381913,1005714842826365405270264335369027903894422015221204022052813523762562442963656382104892495107236286768602,13143681514011552953858130199951982725437948920181880727005,127615705311688316764887603774697678304,38944732321035051327637748905190881,40242806535669791468540917581391340,696981374021346674534600306441713573307886,8825951638126876824806575602612102717386865871041685778767218777773000094515558521860010859754563638433228279,341258444614200913996833975057638725687079334980986360,45370423191272141290296517684030209005921311976750118373315688776103564820764615876299039047908123387816108111585459722331641,26936109643867417779956117622105595,140913745681813451726148126357649237501,44217594235110612588481478073165310,1256566254017106479092327199199988931094159239949313338016874651441311038016993082274729584710612509337087]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 31626440279900665779433731656100286463145010857148522807264501952977482108790484508559581574215806615574314879049594466903411075613948127575902242629355311158592249280927483169476098868513710347507773892123286743120631074462448323768002588993757131538368679636286304646300294215251994293808160337007106480886451024446553630056223132209620346852831968655186199684732083304326390934808304251969368759564730813916289175784501517970060946383856550234944816349272480985139836948829385873061089331365321892981533348759035572695715143242247651981067520115075561948619217186362400692902618253881966718705948185486108016646320447743885189052987512706983879401451578066649865910435487019902835467795602211929146822094783729656579334891676770368607867551555084416957151738236610308719040564816324059068060847074487449020776567911853400684049639066395942760279197915851733766961705586531540783974749040485959765143885191718822514399898416498445363164587550577321926102741319447702804176426014957294094094103510882543525586654164042935375114757099289288323716023289672598427770921798813900783245308269114465408293698530969431616130180941107074209260294439123219976531696042651715126414130933947294817883476347052730599023408493785897182350828244631683376749303168183287872270781455501549134917843676912076568089994190021540289010922834765656833638451280968309577788353219707448388941999551173900027975991958622395970592425250174777714461990599061634155946339645283412794997891400125956969584917056484292493916046834623438364746624212913905212970415550561509323929369830900382039868916160381335464807499532325356914222794322696310546997014132467320514752416639488150520693117988358591192640581079333558531060074180696521728445679764703460595496215093534509978506829720834822557341878231194919601157169447826047582299006345809627676060811519821057257869066076794179700386258025842378338144615853654100419889056733248021754953248654899205051363674787180739387170816042472705607730395511260326538911075296534440296778350651017819224762843999960171264792227131511129621044164237722163573338848590506034280529443954549651227132572026247270965141831328268735537123408939836701236005783619983746436300707140751706819581768832932240923120402357052073474448446637996517747119666565592353306112918077696780061943247833733205607041253716696368237265008966710038193103096132698162989945053562531164876989893947045437210581981547447507726665640328523118439499855225116215651273153952591542654204512856080308282076694904172282586288072460522655413901480591240987937839014166725331862595506231098815045584253922200239490618808025759675828534292207911922304233856630141015298855541937032700997937539337635238798882742860377298198193915352097527337998332714398780309427058604462946180402778835164193849458861629932523077073949335054067367494129883301854589488593819256740487837762561847280652067704697337113057295965734470987923846698269907811237258122508220286775037561707785634925014032205316587231068250752737347587421400316479271207460398089942881772946663690133223394269987515025325216403850695257141247699659659697977677478823359390206225115121753412264635838782625030119055032902776925680005037305376004014345624)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [153389435304822568248575097558592344880501306289454394733699272037155967512896564811077286006671091200,19473014850163799940082901797348866,362231911405671037298512738395688707589,1257866775377427699580484560392,1069699889406013868998261843467,200727545178449032575235703445299701260,1486409877147907927196495103754901710284302,329669314529122172874235331364729038351,297767842471780715837319056215852983825,4753995642296361760984998618642,154206026194372191734505688885481448980,370205900027974678770231356408006354453,552897581957239312368417190901967173825759720463770535334763352189046140490950686666383041748609644481032954762044953,36429148956981105958248067685852699,11196291818525428272729063875952736857623733788,90195552957563163889938319735287247288347453970402073248179742,1372178693654796198923281008507583735670304,6470800266960446090499442237067497475812104292311842364896930075944481,8478229413857051953358979430692054203835706241195339809641529453575772150868607058229932557706787,297762730957931338363946062532938049061,38944762046103104174284890556081702,4040897443360881755720910546472,5392402400273464101754795451448598305646735449265109265686694610871850,11196291815866810011968004041531986138970039852,40242836260739172444785331632645680,312791155741122184783005900997179526411936199702235951640121210093107772649319554368346873283309518996442482785986099,34400789148326948323602030658856500,447606166437992490392351740450328299844841674001001433064397710903,272033990181696795770824248,289791906777763158809924318839562708539,220665883638958728981813157163832845884,3307908780684068553995091125824,41216391921714895130745019278206531,3248480403915251002112605726278,2015838965483252979420170494325955854148586923985504904908794974160318153950864974,3248459852176353591022632314448,38944732330706457938608985564259924,38944762046103104012137697557390935,2177945404801116462586411520497713007830617,82523053139767097156578255227247556326712503576364772457124868901148157994820597283166151468322130828822722455132,4753999269073784576075235337821,38944762012252295673273344548939358,41651368303998896149576560673259047102398051391121163661022204530708420893793160437412237105616114509035053803237869529671281,1607513326817116816081049305043037523398722384944014979,27098388731364037204315770187916932,8478229413857051953346313677026305876320033285231631173700838744647886049822020922501116425512582,297767842471780714951893355078451472007,2384667895700191233506417159658360298941162254393273320164576348964249035530606958845392659650507748936370726552839892523341843080846,22068687851214777970012095779481233,35040082119417532092444621319194004816102579587423320445509696161778501107554107349103189983973732048596210597540825781577369,751369693801302089733476991397339852671764272252987039,26611719848063515574542745813034657,3248480404210452950499029427875,281815158975264327168581900465689863844,36348613544294975211968164664452775,27098319412768532356438579984410281,26936753373896624423361109497652907,180786690857339584946068513693184009900,244591987919674398055284643812219463343,8478225339785099284374141140134929057563367891319972343601108323977188299388322460352330831341273,55317535860915013044625024586561254559322847297931567582539044230552546501864917510739466177327176463202562189023,265863855375864335250280540185618294496,167499441600669651794444627572798400227,3307929331389984325761059301095,26936109630568790988305223232169704,99641144941285740766375142852618590250135326981936789975213804,304684876063187184970901229,99641144941285740409514193093885733737625007077459506186430197,167494411364960720381014771497918310136,265863855068857623359001335084450588410,265863855385767855564563582384811288315,605612774849466358879777495769044255091543142821754225165940664063,42918252224788015491698171159160576,40891873363218994328232226607900417,29856826164950110480574959842731778,167498630591542007573440535197550257923,42188501488573532540896981462230792,244591987919674398055266631612733237002,43486684641930401233451228752946956,13070103765463135331502226614322835946057890073998031693582,181244045019147552061730814147784443644002267834131,26611719851690145459447255248676628,40891873363220617479585525315315547,297767842709465203527704007399515891548,13732668690003615902810059699139143446690659744077180905311,1034939616672985752487077775895377082222132712682476060371155469106664422355957522603610056546,244591987919674398055284643813293205348,353584464723875827563219691251489122149,27098418457641015708441358163715942,2439314166502383288742703567391698418313063,1372146789343310498829525394047396313311082,5392402400273880949522838936029883781950980178047541626184141134899051,121319354978374359577964099074269142554329829451629,26937228768260037665020416604120942,1372184007970581391716459102585496958674801,1677031148742571843706129654745170036008818,875470296023690603337077613609163003635685504832145675377007273846,5268819102129108300886286182263,271180767448148981525418415401665832825,281816538654496022417107622021683226490,181245115454922399173920214842192416816532108355456,107068867971633122527343318207066830716197906067531992282539905,1785969361691524759195950105388141607397250,180786690857339584946068480707029903235,2582562669392993130872510614281167155240305744622928856484113105527985351687004290929670466178234767759111157682897266584,46825518616197769787405677231235006635960620501555098592421988085984077725,29856964820278696837386727805331367,8478225339786434884097833650131236979883064148004315610818999786942493570737234737310118424193020,297767842154857183824535631713420716030,69453588510943373620175882857872405212701578275176076105724890721860835921545888856087492761432991743]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4196794439599397164845813379932994152367230860647186913339015923429466027505213178745139132414624247134179660695968656773190796745969393345980044294763396936582877728838576888081983302171761411545247612698939951152687601255132101171404317605031117022892055634321325986610960569547897105743539873406135229282701457675285906781303211451467546786539177091137803718224900180303785379970741708922325241324561308035468356496217159474736937128242385368279343155662045561142678085598263051781872352778804691475361446674112151885930481745036071550055633164606221703035161897664101105609767988299316241062454801532589542332026257341236041015266913746589913599390313279569825664330149655827273877409908209602107138848111785236268054253046441530609234738560826306890062989861482285865047026616977586828068929684262050617793852198690020768061359480357959303438432233147053612627043193142542889612107319634600510168689308150329892589491304126758294283540952930211895559647235853403656931812192807142287589944651512217599717039152313189231485703662328863690864537906369885986873395811906788219277961014033703908875702596419713268935624685637377550715728732730543790974524111254068691576952313377378628322003129695877641875865851994754831245392808291316597867702610086807026570833050874352450106997718317132211699861776022308054947561547331189836442512540005809889565576207034007226779248048133741604176819972105463636205454486211472513686674911794983602487089750884524587095165262382023175391504236154545983960800808080173375606195257472507183562135648054564138968675903657456160710618842595716413189247498973869062251823813960581523105583249004248311314350452085652454969842199612889989933965357897870785815220834939327411774103725227778510824765370494149803637021521171014397884056897981747918518217878928673630255244299266939923693206343600254488702457380979597254298554130117067364669512514482187738509775974802903148076728039263336716344089832041935683898278895349679954937414892701895017006621175019077625871561655418667925409087741299534894131800258522854372118864077475429284237364814312875732128524949011324280309861552135425438520693210789880628233743022523579443110123094541581087645421432692163106622624474317930090398029056031681438722983810295077324123931541392145335857937651379684442100447251026423693568000913794244583652780196123251420748547681355825844957427613711966815378439093189363394151002859254659302039551584578015152426660956981689883876337763541464337677206220309131219616713465425097269565879415848613665090444229032758920432521430684981275283735098279020584735530795308981454611760304051963207885631540089120008776060807197693096092065381729762445913615580144088021213619121080261344130775008800440361667549216572425671114217287446715422349287472662292267706569101074305432963595709094824495500326216552830627080663800294277979007485355404220491629989422147255268528327786224219193764621274681902779371938600499431476035550190370089378856467402147569553824953833801172746536015625402226882510793299195516108555622647850001913701560191339319765538354549054989944686173152897159340708913461088500573628770453162361838118367901541966473453090477903695348013592555095468225367978394896968567329160701970791646729563110528990163868156298717445229706481412)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1034939616672985752487077775895377082222090807045895061469426620398666739284786283671076317185,99641144393529541040505129081308575830488032295759361959438606,40989747231610226662654755366589915830238679078686806165769865867478990112775333168179733552730519489962906924893132366096721,1034939616672985752487077775895377082222090807045895061460120807483596109074234197414036744549,8478225339785099284374141140134948804020329707261328148850070641636036126026042013272789768841722,187581812547264772852337574678988874852105931230007044332750374410377574318063749807573658988953806726819677626156407930550364332912254986751]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 13418675467061373582943029215315999559103586969866118717155103017063384722485330231246998842844756036018117432643032667357177655745857672053108616963981533617971761065365331734498789047404916210146684070839729712062755688749792241238908684233768826371333856964377206333552692075276317403663283816154942721462785582580525380315447787643886487316911623043719721484059586381627605827148510251500907657093822998727388403485463677812469317790314250414082045256231152753274628894798606175841625260336281761584927404356424553431596269567005717127884618003505709633517811697531381819293986363615787539721549212036573221338342368662514602899339339613093479149287045304244720887455597489158549801347650965501678583493465436504750940752873107029788643393089190521164917222026848497415950567194458724665451833301654311600332882257829484836941247697993396434758611666075962095065127013309421053347044544425038263054313366941380023219676716594930737471053836630266088306969192236431541502682604240514056322605820166088709253637652059630126015231847753365495953756687890036571825650911377644348874250860069697801450323818392758602492012709228635291712732389885603777260844177257180877726652502727485490249421915431815656974167578624868182283034667883081966710049118273582666594689846617872599153461689126414418340991974652232849555023217572795980854263727370283617636123898189997109093428411982033486475412723405269512078304113758879379862433350577686522690756754004365790646059865143615431055058743320752420812765920430796310374250789357385280652337735729932417974764541213535048080806634081077343903290291373486187257538842095281419198311848558808932609474434965657828436732630792253902541710962672144448501923728350610032050513196674552085600442256344000834065252347037746380572235235463363830418534495842869484025814359797533106603797751717670200920440467711595977292702975908625069297711250792384128783392268620372147325408419397155166928681998903913091483474794593038492981621569322133886715703566366385964678074929852246330463230335575254743270422528743535971564634342542647006180531281379951231152036614388748518808889097141991356555375469711706403475561482495254678430398465998977077756295218560945908485923923386420543964109023800209309325339888681901170887086751617383947917239678809845999279309670714066314635406428412040935095747382497266664593959272634420077678282059755619498709740802269272016471571464941655450753092697600266153106578166475367265424686727680102062046143346813472713756796907710711581189187495395608608420474330092083620279210121721927046605491340859528478580555448892851644302116784817650941953796007457193220131653359629992926591430478759154644086666403354626975852021085036444845823936614650463520884910285785445311599023543708000724232977909883387794718870774307464810414)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [816260259358967884815750570060153718898282173337213378550903876131,126335402425901581114145236315353647732188819219469611994643544307668322173280214363253337,1633829188361797481423285119052230555212923670341439410493828267508725573403796674238785071707,271182714648602610782129703237834254941,96422486948861823830493545395259106896647139962886837539088990,1633829188361797481423285119052230555212944623890636831100951859969587583936175964958713522784,1005754760252294494913777607866119355192319910723900377785838498784015617799873105377311593772605747243617,1005714842826365405270264335377169535168920810211923856936236892283495488760459234263916856482792678697571,5498034082870729651213483124280273126398261971017265618585959201572240231089221916954788615609964555628666853198767139429,180786690887019920381739585985157638758,3268310416200443119517873318504,2177973983284185192088931905767614252427882,43242859934308968200162970861480556,297766625527204495851613866249605360237,5538217972627583795296423096582770057244322952104226285450130829419169921582697581386082014390341521762830227601258785391,3248500954916242623680628402801,40891873363220765341770686139247218,30506011840787566422932642013620852,8578357880238647214931390148951641887262828684215319817640621340218994428853278613510179887622774,46360584889641849133602742034330110205942507428814591635013346230094122911510638004630077487894328196019263080601789886114430,300365769800692233538918493205162092809378692208361070618936961225088246590087,1807726829978944307538342774961570448812681,204715716399240931513455381263373740683,8141604117560938647612656664960098464539896412902682372749,933977013870147193302748582864711199391066080617835155,200727545039799747142237425732306905749,3644649027093734715106347231895,4753999269073820604859635640984,220660528963983539463371422983892347546,993848156205877428237341806108847068824440280237320862,82977532836717796344053387033236184950633834235458957748822091218462902406437358971718111653283987989290923141793,1034939117892732823196467248438654808046823916630617418442582527969117620958454783036279073442,3644632099622890358545768164003,37484250253796350409202520289421988,149835152868890094086722495910986282259653003535151233319066834219412955897467390099125981543584082597,1034939117892732848528637039698740133447351833532211639119132899423304433026983694069215111846,8000292136370451080625186349857759538090074498298730416427517755456879846478069617118239742841363943426992807,1034939118742739422631007085361870468926205422909298812061568296048712819280437851151954717352,126335341539640235991676947909270049663976457128780593783804471867266627764723765750114988,1254395961127045608618694414733791329656872276470719488533693273704762407701549278194974033043523332647601,9101171472046419716939565430394243345149766259961122653984000351741255733901869888624489889505957868346649266,1341088528850547181654914001239261407021875733021862581,42837360299877385333459056964807350,289792230989302851790688416096840198840,5659260935662907635436544274318201462134809088118440233563804880041887326195346303573422184864513753587915405158334933690,30505942508891959097928450569906875,335788009321350976820431059985248549092418940245626232168099896110226654441320071067093857366774434371723723701680147027385199297,271180036964486971459933571157525801666,4753990806593047253876044769989,38944732330706458010653372845959879,319035490404372015081274804795230497481,15421802053943064100847807167401568326683205471125995059073168959940124802949023115978,297767842471780715394615212848554453707,29856964834787577542187751602301644,11330123517623202208156931598945993977303739085,1075146929833946595020740514930790803776485325802871649418971640005572691278259522590407459813093032438479,552897581957259470618209821067114823157502299037504346550857520104452100883082527882161959591749646105527030120983258,8478221253777267206093353429178288102373909016189907584505998645679312479489173602621870596795099,7339764534965310485265852425948124956456767097039464983619624646755592856529248326954455857915078128011684574,122771729888842207381113272115604531327845846388409188963685533684521561040809915573027237387227474751,216682580800657772977258060459983088448,74125583746306014296586458856075011195848450563143961476705105,122767925149700321522798056335258558319135594703307579731326917204528675872339914435080554197226204123,122767925149700321522612780850405677418546195978228596335596538249973232888053617236362631210313296894,121319265775392234686002713408165797440257075194879]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 74266327917763758161626890482678062806298357331064483148131485526071356658906990869419714115579529734507098956493480734374711091792171175813581126124884734650778295712114432566074052223115869143099212803259918821739241855665062026325207309124491457054930282158982684919280003665427529548522003768009413062629526991689798275227152286059276471359539004586983760447536970291073209920788290226014410937060398765514174358406314970760871271882584479867497577239175312424777627856914846767516687304304789288343576044971606079535815450074299075487793817887016469891542509807087198248158483146630913939094642727146664707522976943702007412591326138685171532971934880634769694440215967666397131094981232254693206484045666482302731504591323135302376197362261888189532312982940318807412454086907846695099412091970163048432491855649497577528637698293437881593562756553536886757257615390048902359649156263104597696523199970270411099676230038318018104762569873189171142849513553015924060774962784953145421247954908342527448003197633027974611207445402093419526841692500689061326489150981890173015817878465047405790409684399105985582569008070127968912797997944667661058046701699029310185450861513907307758784926946669314590808825105193153713748995678494287878056683089168718054595701209951898759813098120938456348297154124460419141945466321884208341761883676210440201638808873504741243888667530599811308363556330733514422809212280072521626595079165866197445101487641392071429034761586527035409594174105180662258856923814240448714416723575088583759270769799853026934351780748712240565058972567782248968529776880193854631202618224229272395960657389608257525386431803921315686110021680908418916830984470488932845420234120034456403073863943757300465480246084530847014026373917098073383439972478168908567053267346442288990602271930471574260081608828298562290046904449245365741670438194915032544633187559535917959980667761026676830191313888428727853519046095251208279341091230673378765744581134586422364372645214617105997454385383247358397319877970304634794570833283377398728653940253174021993184101096267935258613314372018745231836030928469448383745262878868895964992004620215695240583120775071490846296874966498535876360245993777558159552527374201314249617138496280804895847495153715328083738552578396761633418993015849612933387998644196101761750973561268984608979535969977814243165100762344604985465373350937632604657452198132047335355777447889351666480088106739549275608394863430666849480366294064176166819700843039267255484778438110251462907097317075966956338101899983514518095331345047018210509897378964658745893706759216109768984449862178029752490101120589248560527187870879921825129928640319299036195207912718855374915822291503655877966460857596546650032052766928052045966783747256040166551461722560596760494559268025683156678853151043234330361066977351383312428146534602393152957215615963937792665389690786583142907597899699063535609187718731586455389449500161598623294470245659935721387037033421)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11967030289438685955479738514799033208854724401835464600685,1047162827177465488579187589473709616654515396942238468783146572372590860714383471186611907957,8807608129509460633406830324147994890766288805146803711023033400052774054554433367205352507019049372817141110,1034939118499831702351679151985864351165961184933691272027091677434843969800512993791341342071,137805273882594470039167097401320614033321868269169995213800161885479195303613376813533337672982048120,34238985495089327422093532638326137,2836892236375098085187023115315679240301949,18198763916503880535684250723698779866188754302,122767925149700321522879583918952175973017461163203965590440015156262928331848216669462567875248729528,1034939117892732823195694131521469432304823074864984692709153065488834816666990619178829983161,8478221264719592908694559612903077103593769952167542454392046583836862601485106881873385145609658,1075146929833914002445119207641094037806628312319853870009332962437897742711693720539342959500964615269822,1034939117892732848525213652184387181210937133034236795850573854250187914953302891536834473407,1829384642089930380505036519698348241634663961236927262833481388804720409108502303732687547844,1595389806252153703421801825166832420255186735115382213,223313554942615740442511707170352888021709433775374405825629386207657317807584308084452809,2052652364263082182445058595743188119563725,122767925149702808260530313471255405115204668680895779212123104211081068596189585843816402161551093201,223313554942615740442511707170352888021709433775374411807155367239778745874716079346003410,26611551472500956390102677898505684,199442039594945981619053359259305487696888634886380731665105216830321608709562845333368277,223313554942615740442511707170352888021709433775374411807155367239778745874716079346003414,8478221253777267287619126325423877589441110629293954602673395205007970737191693459498616242679255,8478221253777267287619126325423877589441110629293954602749620449445902822454332135752867768282584,199442039594945981619053359259305487696892654238890843633436508378968761214350514207665625,895967350459632627597507714153466394223267557726024802370220104671147259028038523395014962647650109861338,609280023460873688644576617065908672185220576805927977007761943062541900462132505698892615960306057850331,895967350459689665600523595432450113582233480746028783566147259341282465059093594883098895527986199637468,109371014460404373486023890887874315701082465542700696782848751249160104235262070580946099283507129821,895967350459632627597447005752394033417228572617980960288437325366903808406822024967020239117607487253982,109371014460404373486016480194384037282375530358022508885377222112338295471618038705226222355836153311,609280023460873688644576617065908672185220576805927977012878046243301659389958531905020965423594996870624,609280023460873688644576617065908672185220576805927977007761898482835557951339786648221324698600664575457,609280023460873688644576617065908672185220576805927977007761898482835557951339786648221414790387105639906,4912451969686253841373817515491,609280023460873688644576617065908672185220576805927977007761898482835557951339786648221324713996511718884,5278669425574825219746456317413,4991221952191477257376371647003923842541326965194161987647585837568343250580037207788983624311067199238417894,7339764534965310485278783194367432402107280085641755611269834258778733733939199866229157653964973967272947175,7339764534965310485278783194367432402107280085641755660321664187900191958112229321188663320261647276540276200,4991221952191477257376371647003923842541326965194161987647585837568343250580037207782937666975363152239242729,4991221952191477257376371647003923842541326965194161987647585837568343250580037207788983624311071598358670826,7339764534965310485265852425948124956456767097040670407859118095957354342045449885154374816060857741257846251,609280023460873688644576617065908672185220576805927977007761809258070709521832099002119029186864460443116,895967350459632627597447005752394033417228572617980975255675771809325896995335425602695067635896924876269,609280023460873688644576617065908672185220576805927977007761898461051503563195026729647406178792372284910,609280023460873688644576617065908672185220576805927977007761943062541900624441309801083951475515115810287,109371014460404373486016480194163127464575356999681092844218917794376871264925365928939380292146277872,7339764534965310485265852365239723884648141209012026896479601524776537116784291332900680867620832558113205745,895967350459632627595929251214370722156323292388892357310245348489163748601974619770402229411543349571058,4991221952191477257376371647003923842541326965194563820310212988026556425258526985055653438640543096694222323,609280023460873688644576617065908672185220576805927977007761630803097826372827106133127624956589182660084,4753995645838190659735422774773,895967350459632627595929251214370722223726452275325315383254961685918794157925004343087616403260032790006,895967350459632627597507899428951247036773212953371759371668178962058267185532688815594033425899912801783,1366734840804053956537292051786639048027640,204715716399246984997026656185748172281,609280023460873688644576617065908672185220576805927977007761809258070709521832099002119029202260307586554,297762730957931337921224204763908812283,13350953913623580747805650743148720177350407800637028998048517572114302655035276597752184977862140,609280023460873688644576617065908672185220576805927977007761809258070709521832099002119029186864192007677,4991221952191477257376371647003923842541326965194161987647585837568343250580037207788983624311067198969982462,895967350459632627595929251214370722223726452275325315383254961762157331119293008661432599843149185134079]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 8059257661105895905598826314075658132094240508173964161981581052319624699367705527779135672355249156874662230109081660467929915436385503542648772117387838916553878662198782656690046344937700521270089342699576059805392023820093648396320702490325583196648407304146724841379816402971006540340785668724074210011985752067559043763526614065790957211667153629316071682232813138102722068937318078968733354283100337123901988597202372042504594957674849419149152189988256688201948409259505505020643615874095021220787729113405128467070973234356838256257593028796685421941476452530182671829527305608019489926593600393930653911573910301327100180389545119750217642458714402119927793775936950481336221444177413775552076645921388367983680186045557760269621162295627196144704401664897308391327327774510800798557102714444263146185368660068069958740044197019664274316917487386451802289769952959182244603574642907943704787531942848365336856039110028784936057450408502915330865417225765517363034630016436538824199429651065238647317086416734481815014036153331724434554423519906096364938447795367170067409435400989122727354864132630419284435352344515266246681600564165054808851409580733790940210811205820513673852955724881789000258165170958453621859110565659247686137543467380136884091196543978112937169334065345949486232604322137784432769939083255996439211276547524095185311921512245569779241393073783741311760404152735831363483303698684354587341426279756034531175888507647462903503616940461247830890743427178083694615049511893873942013796833917381170685943639780457422446972141885122991967940220406306455620627576300450996111082266802537352288876257101008494289671182061612319142752109582387835679606991831486379731185376543085199533442429698529090572507703187986773075815886700829769782003001217879937191919627638909644149573907080020149730152539465402112527167541654597564074879767363844749803457675449055334043058497311439147082003468587488759847187859292491198134538109921104769548543217896111276732642796673031900934780509951421908008471243961062272222365567495647637456952522403319447103485820138649789489178282799560456560344508804242925676385077450601459657563117584372174959712867120368432521178681361071224912716993335074413572475993729154738400869671964874310346979494422310743023905112493607610523022845874434662503806842316181333459542347700777117847085792923628139494114677492678124954602255264056319300122754405714681531695289495388775550319643991229060125128666113566751193231738952958632601665981063717807928775305132229487162166987642826401180212274978929903647747466854685075489984040179897550887810785442696590858591277956154910272335026150167025712250896608798464637364362914611078761129111096646440006873274491442042012003239463953145605948504021654512048642448066843170203094828896095674105320107315319695100687475851101605279144038984388260013660040727634046167245973950845199652482943717751532541320103840065947976260001385595842465885519275421985240089981212978413219325492803748352207180186542861421860645152063241345272520507792)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4991221952191477257376371647003923842541326965194161987647585837568343250580037207782938700065093273132314112,55317866131441511660510423387229469592594616718853943756885806460309270398818434887846833205799414372528262589955,55317866131441511660510423387229469592594616718853943756885806460309270398818434887846833205799504464314703654404,200727545178449032575217684648743710213,993848158881901505218739533760214541955515054213410311,33103031852387927499872723498970633,3479275619725248328994404160306048305324994059,41657524977319447509379147341180510025884494835212,5003631253858670246906098067210683084745932504722510518277517012213597709233420276506535420096668017610624220285840731667,184143587934314304121228033278027065544981648347133226069555793316276717352545783497135758354169459432314155700769534974372195862,291097155236839750183888813434858434929340598062315923553119852641735519649320490327204797485264711039600783740572657049668234775,5308433183386240469683058159129,5516497791230301218431796686362,109371014460404373485831206519003541377940281357237816293818842705481134764728253076954734673591905819,9101552229472875678371743640829623294142092650979493510316863237877060650174195926031573879002761224349920798,195846304571209691234776208689040940844425784274463,13045140875029374798484305082774357634208591039483286793760,84326733843337401075605524469487164397250845990954158775795108762135721992581859133626511159484602480277601201697,18691728172160679203506986627179653358829434685660580078986083198137764339969263920029284703841826,546330414350060317990332125799216692402529003939438540164006260259,287039593912250094205926764865189809471825870384518254922559680875650217512588413602812229647660864870696310400606238093795765796,2009098880077712182611919666799948358331960,4991683760158766779976407330370,131243521708245433962492716022376214708932679600991903329799329693493183398317843456184375954079068071,138898899244985975697796473818171366962988764808356763510263388029297519953890821920489608806116994984,826535263452120697068648518281047767163020190037688981898176989036789470894434143606966082270943303020459,2308641084900911383697794528023898035072940,8478221264719592908694563036182745085046983839703783651340180814923731370208108528725951955185581,9321351819491236741638231991996234377697935179594345037717469413803968895308334853085975088364744521491263406,4991221952191477257376371647003923842541326965194161987647585472371388890737456661860643698612632434184925106,9321351819491236688675296607351493606339201946191190340398357127342789058020728454832197320746861753905819572,5659439476003485047920474680148041092652346776372355618362846243756125538078510370105088637775135565915939806026234605494,42269740080219444293412437196156859,13070103765463135331502226938910752933639117512372444573628,30506011840787271275027462660730813,3723878398533854619153827803070,8478229413857901885846950969583567313134627412430682802220514621203204715097224027646640108187583,26936109630568790988305232090542016,1034939117892732823195694131521470637557423064813579075850777756548433228723653906331963862978,1047162827177569240103929313247431458409546417069909395928405464512355265742422523876997181379,10128658852009804880148560889578062680279865094897283892375000669637523966590805936728034393549633717601939396,26936159180811654735048595537801157,1595471651815824086181754016966977393485680878293200838,135618023157807479528903316881065641763612025249070720507971116274037070948426690677476665764998131655,26611640602975597095728192390705097,3307948675236133855555488001994,69453655358316969601894529225341083524739805880418084357494388696081381977464617320447161594466643915,573444107586028821276325444182494193248957339621705310324528118754408548010925031079306647246538075647948,70000501414310158847207697632309767527463848878406767760184168265609980049891835964818528454425292749,573444107586028821276325459007500118414096484945777984718101821093381272233718495756110449759665954861006,573444107652876194872307118357461174310933460045045426381590755875743506320104054065630851272978246774735,8478229413857051953356265774577768984953589570045464689829020944028568610563003660668096628240336,7339764534966044738978980986109633087622677598404587231097139287127244198432093788090936030059836657306283985,573444107652876194872307118354747076242219483271067549078718520852750944546942622014056010712588889468882,568964344695422245558267909211642295923199885863323816100180110006325820611371660866228856978393247363028,8478221253777267287626364325014473091795473306160273459100536197711769830142781614665462720868309,8544983082801533062403282518917576299342145400758367048789201826026727640895451343344032442068950,8544983082801533062403282518917576299342268006390870029679910652587600110101468657023818691358679,1110982845708791469352306451377767663020228062244184813598199985208049626585242401265860761862647492751320,7780120749545908685838247088041019499347776880063574415603230042455449629332325431094888947568384949860020185,9101552229472875747637929483165845154781203298298834082133554223903766129187642275690873314937786824506060764,8544983082801533062403283181498705564569966920024766315817863903230880010669848238866695981215709,70000501414310158847207697632751479298595762322467697641660572026887045030004731843844994585650638814,8478221260739914251314054720979928880263313926022623648742285156709772683848683541557772164378591,1034939118742665313881110114547341901614213400221518885739619386199694838374035380319337689056,8478229413857901885846950969583567313134504806798179821329805794642332245891206713966853858897889,8544983082801533062403282518917576299342145400758367048789201826026727640895451343344032442068962,7780116269235871491200123926107863833429683456865789506329211478004802652642842976617913382449736566876254179,70000501414310158847207694918211725784954885447418980593934767862582360359356979010948838844914577380,126335463134304463168326997065552392684004698013194830135637399056188945426821156811419621,8544983082801533062403282518917581236659629671496376320354042972781606004092608153088399593549798,8478221253777267287626364987595602357023049614161666764347780621794177261505143882828553761435623,573444107586028821276325436771800482060720832513162269768502016145129529409928932554021270740097778692072,70000501414310158847207697632088790318022119900372934414009331480599038559328549378138489284120915945,74559915868322107894776917735947403839131835960519016972501599041768679073734021534705402584135338693745484869610,573444107586118451855873340339176076970779977110958570103056138549993892618658150305214064404330874777579,8478221260739914251314054058371824858023636174619798146137375784534947379245412776010244021137388,7780120749545908685835760350205012650510790378767744008614326487868271845080446329657286073939074240399650797,70000501414310158847207692204334647765329888831839763327737696569008335146232835810062156132692111342,219335195448358231547054783704747585519,1131140548388371329924913086282768959103736812158827987397710182484842194210403180200792441817079405424628,281815159004974888111431009471082803190,568963797815958862357137024232051431246770879736540857382272404530204406903343635951505413174071268585463,8478221264718500142592347195507036471699180410159711721466980929340111946779256742139634382909432,8478221264718500142592347195507036472703565751624131178153688116007379682473090406948588564361209,15421794621538114893372269444487533454668285882230285119588044464237526396592088788987,24978190467495476760430668757238696766329663484,289791906777763158809924283651164090365,4536115777825301100790985240574,221990000338777759957164200645213237247]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 784554128008528349878387960811281457467812221358998695055771263373854407917448694147817194956784036035421162701848616325231633877927684756551812475898959243898932777923821127403511625104550302747580343803781948407457504106928217234663053338930965586889909422668680056782008114926754589813353541293300040422968373081069812968531223243796288491948884098638507487058053350638288096659835845148196359015788629581194435014745250508374735087589174953967878648778349101646614457313314483719694187684141440625025006840113196209270029444943693834667044338427163942287581609997693751113740003742876213194691128174011019129327623210444609335799886011382836635341852721164561023248148959159301033877239584997640846096726574972644960821677468122511258459908048282169918342620170400092980765207588520160333588665979503025763850813706951685076498039843831099506754738529343558641578424624190469117672320139165778282027495300691654303749806633892012688103120147630440140752534805891316215658956374251648264436902777395511424146234654847832699006635995625073602846313454112287293809069336217989799148492486806932027829653387964277128160558852228572907283125462758504944517125176696074738340441455832942901922687727172729281259293316821898862413512416043258734406091659259245297422008638541513290566948324362344854438587436455717142473786377435687933148548055707930659091913031852635243616080841320148118412251548325758767919350082506769904536361259812588244465464136374942128430648971936018701541236196836013394342698207735231608944477160349904577346295090677913310407856718601554738747776167869592576410818765318461292253175846496432052993689846732819869498363207313999382441007130920337203579791322500988995632458132151967839255212586196374726297429568142989231187094004556522532404393857567174611728207706931458744149894477878575243065189287258146035720237910580833331351811103130674883928755285708350796466089022563049783117973297018388134682125207569140527386038699167717742646812430896884121649537788063033692402157083531848887542058741571085915144336484999462418185010224170392497514497887329760463012691124734194916212296365289427022000013209141527829595792474420525115172798149675508275520794737222045339163502736729461759537786154926308364981331376588974245211644001969647263006207266989870070041258970839024738142622344031879616193772462411156631436196876881416882319297741535262627771065165044781162637717783672644829155620551170233866024536616038444500459921113606132832657238732250856340490418780501413352124983839846164767588438171660402681153240250617832740353080276057781532166277190353520120037041056306127428227453506151677030505745421927860154385980273977213966395199565567852953463521218573716550747102860819192871651526351226795034066699934812802446997205943012856371120246634173673878226089720416508531517412060954660896123447986376983383552304911019317293184965308668384000129097868568421240879714461262462363035978868361786751372167047853883994747619788401619539644666479672735870249726666629176924122815592466110545337110488633106452855803526363954599267521807086303001632795447604042961695597327247379689502449728677214563304830004487385839611561427581293779085158552942059247701149241987991947297318666923473313376946)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [27098388713229707026021020586586112,19974947091484538987288310228605271876178551718712484263999301345836434734279324446721,3288105365504759702577319161863,568963797081648111225378826582659367826302527824035904088935432593049867449876238346943364340968228761724,3712296990905268525975161793606995549834717921461440612674243618848438818421464783723632202287069075610222712028431233161,402582038136814802204471474,6771017194426151975963787859548826557903645068601571805250375132139566865910245860200009657088385269983457543,312791155337428337122239156485002430662604913917969969860405719989017019806090051280091689757195285206122459132178826,312791155337428345051089820090909427123660835997727492591691745072116188344211239315836259024591925148402679583715724,568963797081648111225378826582659368001548764183227801690222917850127681709136360423957546376613559644571,8478221253777267435842047800065689928020682281119681066907527456408534480580262741159517947539872,8478221253777267206093353429178288099561669347048341200162965879234805889564700736130004740583883,568963797081648111225378826582659367826302527823619050332023792028682333522915583845141543914975803847118,895967350459632627597447005752394033417220344693263698731486594304052718738044621717312952683242471928271,69453588510943373559467479975818371746465782314527501446371200953996310681616774346239101996443480542,69453588510943373620175882857872405212698966902762467278946414679027968705983117705743185620087452143,346273710737157687651634685515381780976,9216413972019534790233840986115560530429588418120467246740478146344591309955004263632147110885072230502802423600964577297683193208144213677936062975]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 486598045740292373170396240419741301872554513947137630718188879275377641569501722528448956137069633015182464170882270841774051428153554817325877081325257503724093443559146346818816849058796153169819924976817925798130025755618256361879664672426727229052217000229387262662077016807861363652743397506893728381320787288724533861372825330875286447239481733303396292273499765586417357759332094268758146721216951700484452171218700766509013536223806638739353125697879784228006106850153470944733847717067437084544544871358984247260185510213003745847844038767319714491507978377283241819090505399197411557013093176797399134303756003233673535901580718792865998821081462421992844764426775321007831356449964263523676580413057167826029348811628342384557582401291685844873679871415344410540090172528220476965174535315422486184530547894418077163019809272343316933448905568086655863642140267759951151212303697095547818618454655135910767251088829683276379023443612086603976337522687356548297059117227993132035753798350275556596399301157677776162352612009415595685277026279245382399915095491658840969888039347302422253085719813597830495056353163513473285449300487703849940991145796337241170409700313976635611533203298254647224471261506311425149726583391826301210623347360761327705371215938980529908867095358778158547670016378725848476758516549398380143081294043309700736535052857731037659610439294231933811659342633042294567662877118348517117219802614860647989768363791062056437692355207236161061000716214514613469384878699992806096174457754597303389611728424873649672376290338634540543144498580097737300330122211931686450541269649493191765509256108072346856946052624910262594232060380466970777211621050882704917779003162560523860517865492390519947643629619981625707980953403436362637489057504403923593210019760762793350792855363815685080752606797971297860085337748318047375994368856537178970042981266788849310827627703925119883836204998407614187014717588403907009113551330722414369090890918819121482648031496219089802340869292292179748633816865345329739872418910874915207710711392698776698514025754046926605575420861372223042528095695763548969315584517456041346470072393022270721960060391198449216745227187143739922814193271623646370491870725142251839811839459476108134224148645310084248357427431468962694231643990272755638770631971433887634676015037842513410837992361695546332225971480451142088563746798765970770609975803055062462676272442584504616077809982229617560855662961590629900565363913712380524961903675465381996875644885514666542231461051065248002783258018760386617559444145285812098946927825340869190249163487232340241400732866175948261701735708356203683890146573196606171643402561715196149569188095762456348717761872533570490405598409841298531870145714696544320379493639529350894391653453548970071901848309803418952507246650936099543452448)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [195846616803424530073866037025320843347672884654842,8478221253777267206093353429178288099561669347042129193723556280238930498897853008447091750580989,1034939117892732813243817557272740246528524090215861962910518295805030014782895739118368699151,5376637732640971327893625589670204888785987080484066881572310084905798281344799119280530667559899856129648293312144192272,1034939117892732819577191450701709824340718045119037727667405646144394700160940839524123128593,1075146929833856964442953266234540208480899175209567165463978596814860413621054782239073699290707631649554,8478221262729207196971293140936684506145852501424114800775886787329906549502720858649201263883027,126335341539640237206505631289241874060642597947235956170381404438872636028404208345658132,17200721430230537551976871223210777,14036408005470609760543359786660637,658252246127224636905619817128733376213526648340402136964704678686,126335341539640235991676947909270049625063975856384896819679057643286977773783059481605108,1512275597118369773937822578146496727288285215945770181344292840904459592924469726760414136572376170389159174643368756449712547467301172522628095]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 18711022086173272289956153894076771976656366867791400602791796695415791940582698203446727219393598836256893339680169011734716138867443193172685689144469201352711953283124166007439161854494967015822078577893782763598359905107165476127639065933690172494690012137239088206666003699917680636922535119479413911346393003011779284571653613479569354660447558111536072293993814029430283214012083871888469674850848177517177463296294404084019199043005043499976473991822587515388822034271531316183491606564748814538144633994667058502557941213913416268384148416046583847118342533430777601370575424641215432893013974339222626864357935785396925941226927371442197537531965758266163430230736145876482328505606743159852349109626789582565455691308501618553556435807621926933965120120376469696352278348690887217896624249953939650117109133070578088149236927892760101538169927085483611837158292561385674828483803382578554913246916516061312411766586069435245957188918048940175027152486899197341661967049376195136398506563571646659319381652719872896812985094354288421975905296801736888856615228772039606945971824561340697673040851985560266196675473700988099835057128823101935976176397323984264590454974752909044821666773848357920546790650082003006924494792764704095379108736882379627981716551681583819687860493321418938331670936639555012211084726366101396811763799186048313248187018168670856377069672899120514362775013856794073484890171636931663995117673519795203997119949989909325717898774093981582384289172710773086277353153397766994177676928222334870473183318437940419107375465457935110023494803972757817003812536277241284301453518479444886130664682052911341251470930603245180284977283951968081936097737897565029201731935613931407941710127259241352851898408655918999886696061158282623344770458288810332535100469028702234800543059603426909694398453099965395645721606434342897467305002085590534171507010300624931041060873521882248467326463270072291239547391603468176776373511062119858144815877306901852134523432589582796761166957924008682456715406579073236746223654919583371829967741441056267337277771145634973955435738600048477582363154097996983597566142619597951688454633945045924891954890083576501734981042936882351653254062636440585866152230168991243630693659693198588199350671216665693119816101794581798952126939575672200889796319853611624767436300246388275539488111826122079181292517907918916099671476543260197232329547363993319429750781913189831929713647604678692236497349196499922693529592311844777991333536242924720066750270691802178649970629821061849875591757512847160763186932077081295393945198386754630961263224520188305624851469916230054137084176672562657070396550129103770013820887554106589838674581256306534104298812499440492634106377671773568146560318913497971254939730988612047606972770591196292589957268938107024176741723195253886701670318686877663717366667729454973385802039040)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [38182514085995975939713776090908112411528747902051050895192378324526385945364631167477232827528358218370453189895,38944762041267400769707977877271816,69453588510943372952316751291828536111609195290969122354849552242972279125987574954563153970132530442,312791155337428346419089441097294136852551831545714021849371764359668998661116603228044853139069354378578813256283403,69453588510943373620190712387699294441202620962826843551353780281817839898352723170454951846654096652,1047162827177628525653618819139488326753870865278730270160554272481143468025434575399372829965,8807608129509460633406830324155400156723294042456247388790297087872017093320525233491114473979604986390230286,8478221264719593027267472991724160848125412972714087598837739326662992237140009668783771318596879,8478221262729328628609303603025756361506288719848637844731263875401249556430601088533215848805648,8478221262729328628609300179746088380053074832312396647783129644314380787707599441680649039230225,8478221262730178546249648936214615644637310121834052700775214955354928455636860212305426317948178,69453588510943372952316751291828536111609195290969122354983373047717399776609626451880271410999964947,1034939117892732848529299607348032027570945570094990233562568205884632790136279296394699846932,9321351819491236721272348259284824632120200810971139121907343885924517712460594561144152875415880190069421333,1034939117892732819577743603889426403019032722921527433213417071680740542355640082013832197398,1034939117892732819577191342855338727101807653796944189915515037831982283231625921467034744087,8478221264719592923517761035088849748605810404929722162307833066249046857786014397693607161214232,1034939118864082119644555613817351536396212821988410155029707221510252433893290739722598069529,1034939118378414896591657040217042828349499690329294282298327308991050569374807880823881184538,1034939118378414896588123346087486059690333095327808445266672341197299331458564668421295944987,126335341658213149370605878025300715172774777823381659466475536400328234820469779324843292,126335341598927599681099985968432370848326569002507427317667567612125951808418256949196061,1034939118499890989715368575023923513487184447526792738622013653900039217492321802620709745950,69453588510943372952316751291828536111609195290969122354983373047717562075523507251052479663000630559,69453588510943372952316751291828536111609195290954152558730751905056541874739468544306573875389510944,69453588510943372952316751291828536111609195290969122354626523010921972667559773252206154678444078369,9247955383469784257010539413031944808610193529981805890663143890853430648303749373166427619844749326299542818,573444107586028821276325436771800482060720832513039664130883601101467400778153387901508804147898843510051,75759287204082110081181060800793607759348086106178237685675545345376444089758954147879030402709573544962269754660,8478221253777267287620936570764074028466994211113705260658702961864699522994568142620133832111397,4660951425692861327158303347365145541233070311225912926413176858269348019533874995335200115189064626163791142,138898899244981997111905223568541271855439817430860012003234020002949583499802301207563685808725669159,8000292136370985085538278361553220078296264226942655586845185967122679782033872537189928015996366909188715816,1200572635395814000231741379135977961609313595713063149762860926421634201912406366125104747126488901465385,1191613656427102783389511610013704184496827013724124551623260970017779034427685722343581237153402473002282,146827683122313452690710305348699512437431059718053925096236759405903028672256524109990109427500430635,144640432397530440766337803121581891072077890287160712659810988799493075673057148186766596250477376812,145734057759921946728524054235140701754754475002607318878023874102698052172656836148378352838988903725,141359556310355922879779049780905459024048136140820894005172332889878146174258084301931326484942796078,142453181672747428841965300894464269706724720856267500223385218193083122673857772263543083073454322991,568963797081648111225378826582659367826302527824035904088935432576713654651324703604976340917640073688368,69453588510943372952316751291828536111609195290969122354938798783898106448658764321374280181287597361,10275442763433102691001985179124619078964490261192903864010846487759201651690046857882009357452354129003394354,568963797081648111225378826582659367826302527823570013471890254060333903036813001158396697772725838656819,1128900803646213898560856861939662198178286251719846342653114203584925253530242261041645472950703735551284,573444107586028821276325414537909103155823100086268799001534292746401355039702021400414933438283793937717,31402720902681332663149200564451572312216566609047910230966272311277153513713693768686154110205532685326088193083426237166902,1137860329527738857576644559138928313413779781098333472677052603029824337106626442433561687313797936690487,17756427175210457792721861750091674692881509866179891164648597606510164213497097364131203185227064,568963797081648111225378826582659367826302527823570013471890254060333903036813001158396697772725838656825,75759250501384472933823887152892102685551573937430643041047147442116298441400532325669224833538876990091732038970,9321351819491236741642708022629685494142076565799693033508393926297742265571355774787397493467404374613538107,126335341539640236543937981997347750466906035168641512735074943110515526732801882860926268,568963797081648111225378826582659367826302527823619050331658639637690628841066108824973060978505678959933,9321351819491236721272348259284823727494503644438362375259023505550237608788839360827246317153505128248096062,568963797815901824353210450213592948511528647898692707429839526700262499142840166653297112237175912641855,69453588510943372952316751291828536111609195290969122354849568576526378297037241355607772819974370625,568963797081648111225378826582659367826302527823619050332024015052467872441352045448566125452327148172610,145734057759921946728524054235140701754754475002607318878023874102698052172656837181540144952234849604,75759287204082110081238097808130965985304257484409714322911265004924942226828522152579726507647230784414893061445,145734057759921946728524054235140701754754475002607318878023874102698052172656836148504462425990477126,8807608129509460633406829959652988519509251038877800529846231148682580921668633177352909874200976801784771912,135618023157811458661170221115450005882756919222685274948969668453279263063926607021727904951248729417,126335341598927599681099985968432370848326569002507427317667567612125951808418256949196106,9247959863779554453269172461034373233308954154494915144167956117314618941258248308484901993994646113359082827,8478221260739914251314054058263978486524613689356062515088199189816400131633980766039367378646348,138898899244983489081614434835953686825157223937886741507422914838338842581047054448773272206854698317,1110982845708758872300775971913210999399702936508165963981525126270813011081211176125019445097836845315406,16554934467505795803875300216352095454424468176539695376870862758172044655124837228305279577339215,568963797081648111225378826582659367826302527823619050332023747427191936461669300773704998618252791887184,9559871195243699708505126870445681028607909177381219220147049380795168388452869366088857305940730850347955537,145460651419324070237977491456750999084085328823751662404480623400717235627092526843711957679017669970,5366550819054694341215282155404568123651886667230827727248355198326932852698332751239751490082485893094975870408142730579,1075147476746760331226419650600642828602435593547434397165783486196829643375597157655286557895708886807892,660021786303686802725666002498427146507359414092258819612225862779556399590079188393462478597742354608834587970876757,84176427118044797363585663908067999884982645698903900017297028377256271361991167774005038018676052868949434545494,9761699073450826001526879109232264679398006896428028498570180613841828886780900116063812256903692209700844887,1166976464263146937073379744927451297437488913254592473537989980908509185116298968130228568716785167218008,1137860329527738853598058667883250818707731486841455487047169531548768719421226897747314304540042036622681,8478221253777267309851207458988587110766764270890686809455126814164273768129669239105004496860506,1075146929833946595020740559417569707240476329593684045183251243137804249203683073733580910513201728304475,1110983392621605205558289099412018659769004244628821222716108407326036595014383886852725216241876717385053,1075147476746760331226419650599738202905269060770687748845403111916725971620396840748728295520647065482590,568963797081648111225378826582659367826302527824035901095780213143833211380464335074178279782847965410655,69453588510943372952316751291828536111609195290954152193578382696076046598765388620496419682221405536,1137860329527738857576644559167876335723112123775531544502728987601832523835782388076604560181600651949409,4660951425692861327158303347365145541233070307930082409078872126749942215487612411244960926513316250496644450,568963797081648111225378826582659367826302527824035904088935521796031990800364589405689358741474801464675,9761699073450826001526879109232264679398006896428028498570180613841828878804801865669862102232123555849549156,8807608129509460633406829959897572170687905008550031316339946066318125492025764002677762362558545070116681061,143546807035138934804151552008023080389401305571714106441598103496288099173457460225280949248967423334,69453588510943372952316751291828536111609195291020005995631835726922152158695623361818495625860330855,5366550819054694341215282389044453427958992399534163315934697048673030249031817411665669231314395856699635593488103486824,379113286987879474871164864361633967295035988056620851935264157328294969085338526061291970728910092460388604573482660549091243369,65538393181146735252481526578034766140557460555076734662356365573979335771229970791827904448448677609177090209130,1075146929833946595020740611292425685558131879353485329075433961402757379410655763410578546058283806995819,1256566253950259105497863057236804514760760050891143320707804079215573102686573853520753333443966384846188,8478221260739914251314054058263978487528999030820481971774906376483667867327814430848321560098157,568963797081648111225378826582659367826302527823839729689543327633294231137682479938359985585638080623982,1356792295580307373690776505428555125309903014157369851579958333707589315225734021729784804719,80569065710899267910847900695608782532636647228058939347114426291342945042181129889217352996044830387576519112048,656327848222774820299514842489038682713133188535652695504432383411352329265722547409529645315221028663813065224074609,40891873363220322493805533695620466,949721224271989566192170607164173700406454748601275312755718161932996296448261505756585771527889215403380,1110983392621605205557985542559934943883303944946812083824367125382260881617271516161569967989767870199159,6110449276794632155042452243911342269649875433672124410045717959189620657317448089847812803830003831031313789,38182514079275919992080821021615272273781311962587923288528279163354450794010152510513316452998444023105605186942,119213642721927927145737204379343030494799338178879037568732172132842077244122776310916276659909932417,69453588600580915815080203153326590723428268543659388114882908568007175080461465825857104249670972802,4660951425692861327158303347365145542779115416091544012906570316430927606774975185224170074888152464599659923,3307908780684068545184770798996,1034939117892732813244148895040316993968100807273442270814504932970557890364433146523158689175,19807763923186488671120608529501713193434431953630259093502483522428722560714313198584154832060159070217601983593678449765066861898216857,41650803197937398917451186039425639907417552340746995251473282988551371696061873418506405004670604152243047217290835833468320,40891873363220765341790477348550049,568963797081648111225378826582659368001548763982262394592523062399072211494265428623252743433705295558050,568963797081648124156329400754191558272120303256015309549972740580530456048480405098284012571770298152355,69453588510943374530801926088682974609358832164988410224464285630510555974145242663965339007263552932,4660951425692861433088650450978337245365209524274281899257552169798181224688485848740097592477557222686176677,568963797081648111225378826582659368001548763982262394592523062399072211494265422577295407729658296382886,69453588510943372952316751291828536133001558103303514964907600390511501128728555293937790428922361255,568963797081648111225378826582659368001548763982262394592523062399072211494265428623252743438104415810984,69453588510943372952316751291828536133001558103303514964773795919320560828321858520351016987324954026,6752628889271852178293482094595926613073088876875401890719967011332596088012783722392170090130455247403988395,568963797815901824354121142954877073669633066087635136855001089090994948942402266876660107434460331488684,6752628889271852178293482094595926613073088876875401890719967011332596088012783722392170090220547033845052845,69453588510943374470093525016322168570373724121146328441684981387059934757646814669241808964640945582,8478221253777267391368838502969014717058813361887064088691791840645511649242544050563504683464111,69453588510943372952316751291828536133001558103303514964862998900114602191249586048728008915236795824,69453588510943372952316751291828536133001558103303520081010781150270428954754761422287253717861381553,69453588510943372952316751291828536133001558103303514964907600390511663437532657485273305637980321202,69453588510943372952316751291828536133001558103303514964863020684168990336009504622646528723529086387,8478221253777267391368838282059196916885455020471022930387473879221304956569767763721440993588660,568963797081648111225500273045674099133243673527300519317238738383913301139947076621497668430361138410933,69453588510943372952316751291828536133001558103303514964863020684168990336009504622736620509970150838,4660951425692861327158303347365145542337403649896746474705081742311630860874288511279077323980830165635806647,69453588510943372952338986993010907665093495032543350249708103647000129910241618051232102900503262648,568963797081648111225378826582659368001548764384095057219673520612246889984042695293067072909602751362489,69453588510943372952316751291828536133001558103303514964595340946437411823328989528946786712047171002,2562385144524212933223432894947920368133399714099929765763386973513315672693901731141122082509408109267471807529942627771,69453588510943372952338986993010975068253381465501423259321300402045685860626190736619094617186481596,69453588510943374530987201573535788115014059511945411672538576541518713468310663243036117257066493373,69453588510943372952316751291828536133001558103303514964863020684168990336009504622646544119376229822,69453588510943372952316751291828536133001558103303514964773795919320560828321858520351032383172097471,1034939117892732836765079589019461083504535907949185879507523225429368906273160108671934510528,69453588510943372952316751291828536133001558103303514964773795919320560828321858520351016987056518593,8478221253777267206095163122473110281809812577194472530312384983484804759456915779075822439216578,568963797081648111225378826582659368001548763982262394592523062399072211494265428623252743433705027122627,69453588510943374530801928803001899203139685456071521022189447256852001265528908401383134635680183748,35039012906577386823601143503938210748775948246095144196726842560636729695195670937290646907811852318626215807981050457601477,69453588510943372952338986993010975068253381465501423259321376640582647228630509081602534506338825670,568963797081648111225378826582659368001548763982262394592523062399072211494265422578328497459779189454279,568963797081648111225378826582659368001548763982262394592157865444712368913719500283327044998940242064840,69453588510943374470093525016322168570373724121188234078310707011737097067953973849957740437533996489,826535263452120697068648518281047767163020190037688981898177212164023508543182389016833424141589164438986,568963797081648124156329400754191558272120303255917214868118877251174097864227277132794036653190444856779,69453588510943374470093525016322168562145799403884771490953918535970265980243564961955374599625618892,69453588600573953168116513654341771638729818888289168658928703263173596536948287709426126799453140429,69453588510943372952316751292491130757052271912973063447091550243114040495726420463469386508770850255,2795186844312189267591947046988370873838154983293158858434353089967302138427044767358341118009802570486858196532664531865840516183519,126335341539640238642068871421679141847071817300851789809901663809200410347194046132368864,38182514079275920292490668078044244534536065045619781049830395334187026516434056360768317372664098726029377517025,9247959863779554453269172461034373233087976945052784505122982339436315496595277635880595901078232100883248610,976598161178123209756212869317531850136045485509212891994303751885008731036247936272560834366249520707044,568963797081648111225378826582659368001548763982262394592523062399071546880267536165316291541170003228144,2024940095818018809986826799073202661157311811536619569099047256065019685296790245339448849908,5013508843535091551909148183554655619380422273919884988545503996786956047011319264128061524316141320714890268710669497855]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 39371008347234911463234381179329832588278661767524682133471275928287103624061158412165742848810837381788245443669003459666659713412677101583570436041766114811212312891036821461588674709719587651458826999236666270390428787692856079879299939121628822893460737805177086628191277315127225067932096461386989879775816555624832205104510130520658553707336054566946424563746856297308557779543286344274030865229887450636632931987706880090796801148618404689031610221884603043667164351319962786431782023631579026873002980990501807590991025225153482724776354482414389400716376074053304852015073693437115389999066553724893391742401176301715607199002067768836502678848153656588380834579276004977368841901498042938961706599590418186027914219015553569326888742741766943561031889716835414804498491655962900095868436090327215917092189086785287026206020691883195342168289649385692678052440653959456017511968832846562252463786264533450562441449631953655110510831680987050681781563647364066941979911425185029165152252919935976004421751329002911802375446190755356629664773565249500138576523031001735001435062221914312829785385250103426414566838778453178113668563516508218183313313583974803468209231972297192728128718957409725735663723646577038692804845495647338619061392688532705992742235242818889161081163387543204798587842998961819248665424059531179022215098971590276195199344024073848598819501287322898528053123679061906020984262185074862301575344978773870978640081852053480254007958636970763939497106485348614789895548814167983026492720798569533036078726127062807083840930727364861894634824680377812365212416223151758065331953762586197773498919415168384096657464750397864563809571028133629868670546914488734631230403338697969238298509011934498026456864851063707537619634420359620470999192384648817230201546064552312443452739186400907709543800291127995093328009764101950039834413859916151713732636437976553813543381630280092328823591799518756576952421614676466142278476018288777341257247143121897609593344302516903638254651420899521149570169569720457488426793781652997687005819844301105141581934712858509621006248518534693769694713403349618838116002116626650947986120841620516391717642733681381152269762205246090503120743902732146493758772704492325482829522781430461037170855756583171941786384549399481493112055187672645835549163642879481683316372149088463066649690418881762734588267541306005500078441607931311544148045946939497563754339586860832552023914988257218943357861670570554303181123577604746070204006142654755706787185140223429579072794597865652949911229059899187530773851457926730618941595163832786923132859863673459036731546207630973325635564360766337887980807817763163039416904236752276883310641237231129283822774121716493221928643210056855547882572064732490645991939214403447509587298715684688978176028974163671119814281998955868262894485048815452234813861070189466534860647885640718079015423624413290667448102180150654435205682843337679687299422516688301918814767520011940376627136054271528327201134159533113439948476704007431083047287136013688541288230670073832935100380083177868243096872714614836005017978888224102579625095233791918346841262254572160207404165752095475580701171066487339159043019359205285431135360511850482363783934869581991145343094667420974265192942694415416546969141570268290806912131008782043388860517115691177820762316446202964005475983745874437948573848868303031973140448347493008563317805839274811679301587292357725554945662729785447846961489966851017107509656224724998487864686020991106897505570490212782576076609989)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4660951425692861327158303347365145542668687474542693536501948927173199556561022391281686474298985774183462429,8478221253777267206095163122473110281809591873888420763925856455807392299819069741119806680184377,69453588510943372952331576299299786831746272799849249879962380262345724556551048084008198920470640187,4660951425692861327158303347365145542668687474542693536501951119827156078774882673603225101530688298388928060,7780116269236138489579614039868161401228992668522667227504128736073891382065003892121465736698136988009739839,4660951426513180656703341807972181690860442859137091173729538369693162346179707086344365843348214196356625984,150928778231281600049175550092870695165550406691369412863211703771498830397083689307592746603836421697,29857420399141067405472844320519747,2057532671439370587367121822241382618831502577478452498648090601558585028772353751226258110022,126335341702689976618931165287813034644073165731727411313501814477767600590439749316097964,568963797081648111225378826582659367826302527823496372857944765246472678676402112248063558625516801079214,655096535529137492824131122485909194781724446683450650296460856419034393070741629534512918312560208262089495669749680,4660951425692861327158303347365145541233070307934502003655009427199321945410776442862387111541856962112239550,25802953768161726200046695949075828596105772235868902827754738575053147589894949943231,573444107586085863756586327067110141875037289297325476380598247499257746108446931749410379656447278561216,573444107586085864751475633498211642319666718329320096444840849948834698429531362086946736717164680689601,573444107586085864751475670553491326930188646458878778119326650906360201646552918871633148206078681528258,7780120749545908653247661002483343128619519412210028330313628560108101323639342194818615332559495968470448068,8544983082802383009717168142608172389029186485711360389390140842463053040291432832281784789088197,70000501414317122040598916878308992996487517367273904739145645763388854848721452393789616524506544070,8544983082802383076415221015781676662528388783523213282538340692543821397876082376880026953037767,1034939118742665313881993538066566253508128275636409781290297549841780324872965627323403581384,70000501414317121797728250070297820668078000435053405713813247995826909024057943809979579159587960777,70000501414317122040591506184597804763272221751182880680159632142959658226003388399589274588012459978,8478221260740217808178799773117111715520533691549449573338676619984998065383437618848789568796619,70000501414317121494171397986581934967778318425914513972531304220113511911687252654731327050740774861,1075147476746760331226419695072042101309186897408280485600563639406625942355908548365631251125891057694671,9321351819491236688675296607351470990696664936500272651663183361207891343863808086309517101966801932443039696,69453588600573953168116515463814102734732671752097473105334498635061002463655614800119841222838826962,7780116269236138469208257019463168911135368017977620520683426111290032935969649380279475811261505855039846356,568963797081648123659674001240269777614285662790825202727977669460424000376172309449258095123808806615000,573444107586085863756586327067107270667672247103853713395033789272355715290014795844700596931078746388441,406371371414397342796619681853752632637158592538637493521062186098946329993688412511637717000526601555269314165192666,1075146929833856964442588956530793569077043186256079527368020165935457055355005636988131006087798353672156,18290423934190685313320617176634067658649048283099515786018899994988066376132757724528620572096477,6752628889271852178298953196601715644448589779440649870698919641682999900430814344912551367533872033449490398,655096535529137492824131122485909194781724446683450650298670347181048615274285006064785008694838810455990642445236191,9247959863779554453276135289900956902702449613453253220334875003094970023234793958844083880153541006223063008,8478221260739914251304102181689729757339180705293354861439531838668517840919364065578004468840417,69453588510943374470175048979525119329453430603881103062115596087583087925695300799430592275033470946,568963797081648111225378826588087343161772210305773710868323961218692383170933528740219326474133690234851,204715715824799277322536689547646482404,1227449572301947650760616307589414739145178659427092876754104220903043808361231761230801926031435492341734,350923655655844257118882007346565789671,46276500377986644264400979980184624873290120803447345135494924875916636969838114464109948700695673731342431215603778435790824,1292750854448194263265023113882812438319738352445680153475881352160642654840310396588768767726583323241473086549332901555303993776211558429472748,1034939117892732837669705286185993860251157288469700702433729939003990378216269866140029794285,8478221260740217808178799773117111715520533649643812992339765584674337889753302441957287954331631,53011640438142138832710013760191508410298200144919263719326877763477026802,63734749180280083954386920145232031738656988201480801612621645540556596997306857979865380282723637647700368930806,8478221253777267287620936570723627523635848325341752601480028745901148211885982716764428901136377,568963797081648111225378826582659368001548763982262394592523062399072211494265424996475410703801477347324,1137860329527738857576644559167876335723108831962947879961149539892486362964191121343771796130477537081342,360147591223109717849109580491102748398607007063699535259003519569820116588309883407044160461376224728874676214853515004705093631]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 5149253314000871301335360676054024598168372052095167953335267362544730272622224540701967967996897184328543395918076453475605973541082410559698031382412616677591660325672358506260217599429637895388022969330041225835336273735759316732259876180707421042115741788570266037408940882284300764827217575238702998553282697925714743929887978538149754214470640177621786431738973356823747274810174513751559145014881572401095919954594471880630070961989931902958006087985013991737056631489093824894483122199877606079324909637675011000931095197301846187266123299508600439843819361808509533539895889290620945787175904339523977240473411535254325743741852420644170435477059415855951334262059213512171609022173873389130239361154743574056184134370076775978758177137848502476001640830581927758834749068527901290160710519697879154101124090208778552157920316448930442582798216634755894305874506016286334499928384052706953201679731346072704025908115041426348393524860535752951257856045682741857638954882831313197395667228398559325726060268305663714158188945945607501713748998841567109029525411322393840856915236983420609039143094035460880676908074301042830891492304006471517294122501705329098676985943171254036437870856323889562524850526443726284354196658088086963971066939102841361940895928401102031438904537016676720972084525278694215928401661268573011015078709186720914936776853112998641243085143139487713653041931705456715215170922860467680533572626339866129566358843837792390929559852190237352074555055021232201165157367050784966262206127885280762601289352649228890794913509190095197840944267987803263707000055739767884380870722723118080592599552632905444831283263913106724030634229403228518594661266059349099968232561738678446649805263855492147462384570875805544264585231284017859680142110863824144328199350352512143886941869010726465767891570539911367629484041277415881024224335944697267977928240963835953043549127184692899981173953562987262872786356242532562945688461111695679929533023182108275995215967129926648018817747945761590775293434230573692365849129765606503762156632884347529466553377054081981186422793646484767948967272842824439622206721331391113575706765482184141130237542020405828343660333036502097093855825011610140339883775906013853061841706909893671914592314597320675677188127152603132493694064357729357930236133953645416681896596575731356000311376271120628749734488010501226463345838030377135244924543423901811254279711865635708933158826687476210230296291620182747673734790114107537191378787736401014107019250421941228692185641333586860007298006421828827499548211809803914288179945370111744984368393119454253509103691469456420474334196376249964327666020601924438086958604355309870097082434675775860850693988626831615641281673517843153675411364885544189578988665087127574066706822990083015012616269452354336484131114400566907369740090409712916714595458071510417878342478246261012362441670275968773762611833920919967939536225076288234800507175709073302614137207935978924478197103769650890439751815988376041842493514642298965246614488)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [208512755167798028472991454872654425019553665957756860366558542009323586248901955972949792404771762910023865695418543623435827202,568963797382029457683414805533243826270497178154812955226427849660931292481678251629741383792007210711043,69453588600573953168116508225814552602188788381056608568490460161310613071043697801446034765774960648,137805340644412554104144580532984671425387162252122511466982983962712696221341525157433292931681335306,6344158338535688459467549209142812807403112280062118547563209342361375304556725185019742530958182371415875340583019347718635228235086330253105281046,40891873363221060489695656701376536,774433390253071038071453358120805475847677941882243450121492723295074604214988046619304011576677836741803223856375369598724292990069089914435616,568963797081648116696480832371691295669133829687946310240373202957596456889406842034580712598427156985925,126335341539640235991771314307435496832330899171386996437596444013086460801069352724052207,789893615686770817829334525533406597233678226339443998961543067888,4697654129345048485236644608354564524616360124286352704045844188793343920268059690686798910507461126222100722,38182514085995975939713776090908112411528747861606190965585214360689713145542070497403119216933394743447313823989,142242973697415079929322840031750830327,69453588510943372952316751291828536133001558103303514964907600390511744567171072829986907157166143737,27098557110553226147544162929948978,8478221264222026838673244754505983551209573686945135805838133585592453796500192218517248539736484,408833996801671997747387121860011608499976076243041587229822920290255341373906320011027220617695089975416521647831463,1034939118742665313881110114534177061343336626886038316571913091749163139792958574734134589864,206045106109536523764708138832599300522,69453588567981377546816605701276829417159394801197781068599477352973824428992546650084870965575137761,8478221260739914251332146572207309142059546613858033419691361589366268232701252408806392341838307,11630828274861572319371711951875703472990273575434462312226430051564709707851145102945554333534301198084448105775181905962584541684152816,3291271185279330040382357372979062973208157897547651004337151037423516479311398001215570321920558439154888196211891562416791812419323570970032086578120697461567106580593151]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 50178499467830333160177670870096558681361814739173487284911219394741522989027262867497305954844048998054791245761658069442424036193612443620134514192125068838652066047470454482208888774432417324975911815645790900831322662195940800194212344207605910124632424004867027150149242665779905302436554821257815013188618774860445197217906303878504629034291998446288019808339612558015737117279583674978323298526309523062797534649500540583374507730850260923446865306739602510769648606543486783433763066043521955638402186693630430591921383190424106868454298412604832794278832780609017062690124606863216159478537348723472435188141194746469050016115437211363814093817676477219777379894175179848884225670214270588623373332356719573503576528654206999135213179502485692016874398025572642697870234126360643292681585115694328971989619247069838209677157550747275468297106730722772666376655259762986871495051944715094945284781446865059627832424695222248961856818794809391845553200590698693505547621083978382258529384419776273736881518446625898672669712021261317371441643121017170092963566854948299966468649268964489717088947987715556287122511129940862040582107557666439848351501074304334684656782045294205330637030606338773608703061673432780023878886547988903136245554987902542572048495504022761470448934066438257706019683067462872778114857822783446298487255487250868484018616518738360658379150349589715117601440240910324543999804767166304945812559960476195276355339464898925159967164694761671524000735653199358248018578966904014702644527514685533627766725027091372502053403025711515693007011382059410318082941485777315109055485152124923703254708241525251253608057387611530774066803629548839080885926342207579129149283475610744709272872314197017819441954609700699363975109765761755172081335941541217267350161713065423448865407604698834185608962589386773022154319673340532183941357022844670235550344427472683735849009196917160871459856717563337130602339425597222696959093256598946456641580584723140703090909313217699106047973657792765697774935123406308598683929740855387297101873277707776594273500259027399132779812863108723945716088163631726035151972162195050750599346850674583048516481039003352592807083521246127675417755972459653033655256613522179764856647195260225284112721544371275747256735008703854003133170043374454332600607828209693535566235252614436441775877884135919795599137755965363613984708298267048166967108256064279610973998839235000897170234161736046886390110186084180728886479508806267502044793623655040337149398065506851208513324867552844887432532806896348718322274223642521225629323274831170466974585258092948368094540707443153461601849078713728545831248109876407047145479811919584222340899325821874669295425068907723367353239506343423134527427832382073277103069914953942116581117571359884846807541300155707873216496595300118481923952960595436419614433102522919479476697011876110797504)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [17363644250171410975505425225267843,69453588567981377546757320152470801000422518999402924750473779697327742455799421713763609208273615493,126335341643391761948229405011083629091662725618157640958557400023902063121207410108250789,49605880299609050634352989502427573346340786446165790309444658376429498041423267266562554338471847795479231445672,12316335193100664817942851298153938340137854807521668100692927459050383962128684131777954493610665,251163656181563792403213113066574855067336074569304894278913470427210196398866316388809386,689910834179274640224644591044848693322077932867618153480265146145017531829427317650360544055120508336812,689910834179274640224644591044848693322077932867618153478437555332944103306374962563137910463501965572781,126335341539640235991676947909270049666969612482034282960529096474566552658094150421428912,69453588510943372952316751291828536133001558103303514964907600390511663437532658223305211367087258291,5651749553596617852720288489839400495694462426051527913295360453287478097609705028696981480009071236434999989,976598161178123218210829623755831829724228574120435053387204159736027694002896695814368226198859423005366,1131140548388371329924913086282768958995890440659805469213284795142284170508159975070272289323209625549496,16821932846996395246220933685932422581573585874260001642980545115968373218241976483301757315824315,949721224271989561716261479476093921008014515279887751851612804756866839484085713718150298415088835607228,655096535529137492824131151006403006342650439396260170402184698324344512821266773884969309353975059043787274790746813,49906493750204101287522842023927198303219735869511912503640493199128595592209349426993851936210037254187359779518,312791155337428336575126085809072310563159144787589082734788448915199667076892301164687754212574232088314429629905600,5159880378671994836695163255489,5229161496000262736144474487490,660021786303686802727034405861951696427764062659365974195202264075385221874156320791817099079477659335956304041720515,568963797081648111225378826582659368001548763982262394592157865444712368913719500283327045018731451366084,38182514079275919992080821021615272273781311962599440816019627293518373366573190757011563467247537598044420815558,5538217972627583795296423096582770057244322952104226285450130829419169921948072990718807743941262729941900982515241925319,1034939117892732837669705286185993860251199194106326428057077792099719553760176267095829494474,36672854840491326939714692990679757,568963797115031078192815385421503391919821324395266590295400015098198066733923214972586332267538851379918,8807603649198956252715678449849207922355154733616755005569274554105325688310452508027876415705361506721970895,4595523598869589429798723435217,5546274849882171405108670610131,69453588510943375259406518527361119116461603383912941503994096298070539612561798207120211838010243796,291097155236839750183888786556827636406399576799773755786778961892727541473894465072576571009487004114229234243570886421504408277,1366734840804053956536848591323131523087062,8807608129509460633406829959897549554051570428361971087003388938647750079687465029848057991902257239128390359,131243521708245433962492750400361441137426809017901229152838456916932979707471063334933945003328781016,69453588510943372952331576299299786831746273143140225117906686727958528248027000742513943866431879897,1075146929833946595020740559394953070905904368454129892755128255661246803046495390571333082243312824466138,1075147476746760331226419650577121566570697099631133596417280124440168525463209157586480467250758161644251,8807608129509460633406830324155377540086959462268187159453739960201641680982226260661410103323317155401939676,1075146929833946595020740611269809049223559918213931176647310973926199933253468080248330717788394903157469,8478221253777267206095163122473110281809714485505774020236718466395696061352309879316123379415774,8478221260739914251304102402599555785437256323233585241981297090836590863777623888211050674371295,1075146929833946595020740329655305950962979670575254958235458232046973771596759057456198272883192777259744,8478221253777267287619126325423877589441012549579339185786448307502792983264108456816219145747169,774433390934532282649847315569191016528700226218426947279132068893938783293089653009385896560669902841912326337206542932467932257189942156966627,1075146929833856964442588956508176932742469579812835309266228807932462313389958296405292918460895205636836,4660951425692861327159795681458199157499067967264551962253795373512565741511334852746582064493407691365006053,4660951431707867745112939899670370754850073257436827392301217494600606345617716536300779977330008998067419895,253903155390880393044806501478205209338,91719933325346947516485381854764740431424719436541,655096535529137492824131122485909194781724446683450650297465192687712776402278214756206428645994843574463130725628672,140913745701670062297815130476147030786,44345144914195664203880551970730048222394119593697013661325170346430153038813409257233259644958157912011954043651,20991059103942352348966362275413363649283365521316954374271531864107345595267568598649568864746812877088262167812410750122760,20122051956273055667550300398205706,69453588600573953168109097532765932014972569576226419049128759707505340608362205656523430195166821131,5124464892984450321182701444661814046202975777125979412614236961246176586308460221390263070515248320646489678929144691471,1128900803646213905523382171678487642158275702150428770426981159847810578521701658418356551287534478539538,11181592080266406445349685560788522090120060008300819223203863719977016036759858195260606926404372,4697654129345482357603314343350127540159258338682036193131088942853877717079997228233754976115453195576261398,154872262893916047589011645136285383447,1034939117892732813243817557272740246871815065452824916806672799826388222291719523469222853424,1193853401169280587600069052294272628774948659221359156248771576692861909921151272376614683536708333583153,2562385144524212933223432894947920367344160830237560815828912122572094814862291247874532635190332609904599486230626941754,15578148459308954308956952320293696,568963797081648116199157595961904101347047688720658337692291516287771122620109201579952087316732091415363,127619924280691027370098519374015413081,1034939119167624134054273520114429381636587714728599616401829232381154366959950827731147668351,55317535860915013044580206811142477411228438198783058050603439186488937716829363648498117513173006066074333068160,8478221264718500142582395318932787742513747399157144253093312885553415393571635164009660655188885,38182514128552219666454441629036459794623957291229693779004874323878295741006726840542756904858252800363371543463,171958756401414012669051118655522022465904925410083594368221151596302284230246793431454236211430444985162390431522587006604524543]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 345107887312662708969370259793990918851641758694278592852447757249891520856088850261426842976837550957452886182146035017145107179207798496908100373503324204370788282587011687968073399786820150819108173706397933866453717439340537928886744656116242494774001572604443544495678413525955610311417724417276001903443553401827392146874504397859695654777522245772111520469755392462439030158742723881244767518276828474679361784051706062204557720906780375620004481529883644548953208487522122906553411663137766987326077509102105989848191449332495788095713893969125526061697016036466558726701729349008561567414922681632839909351812136129144590011593957071831083377036194035521577427814595641434843420675958022384238052413856570023007092839639204104339166091027215057051870448760071821131073461507706772108874059145431228049719438908185529142116108494033238882873779379296470855701328693301882970378741074318805367988938928313836441674269259495113304829801163105646492679714714805677426787138410644061194273610403947052524481934134469003385895707221840060236483508373732226240900706458130344602952739944275430922008249817237840911596464305335529682943837189765530623899952410476883879768109621591647030854774891020123293319003822262095464960723802007738174107762800793819753567464354247947028159571994777691608432015428440756544401560983284607743817733066141759044977918053344114885543318935672339582677969159340314178847377460756718645885313893695302761163946388105125354070874742464622106733273616528541569587289465061759502897938495534001751346341076721418771717523051270399495428177784320573944334825421577267421460569596756271472997226991980967078012086595702767555127073040535565264296806669599326985300109429298008491211485592467210262363771766650006705229617311088319542369880064038149547025295931948812514497565415671481275329307162558054581953379116409136529468468609108914723946185079404106382127310800832688951968984582544250445670739991008933078199774597492123736511744161684965996099092734217059387907021864613246136250347587528110781088334204768390910812955378045940003869060386956189743865557841014091886094778287557014409917223799647376238849176122193481046841332624416771841579367158778452811984873040875899208997824842114593547351795802743664711384843738484835286093600123617934045828842654362659878960822663805855507011691232638964115165102996369415265750591121351663490792824885044062196835193821887129690101599303921499273560375559777328120237347048712311022429081472112610410670978682660711168277846902094610784270043064076633401914657833636815623960698733874005271154020504983673313182760752052750555508937960319734747867498839058839876931378798481305632721347695846663789292818894922225625099331274532690056398273489565449688383635797821973165913726171706215631150262769905400121296646388516891959432394292847615083464942772160370631546124949028774196290340890396503255058306101163144424549220014924378010459256007072100331312346083946400941162970670992874136951702601948188782429342896842593902338668843991973901096080521568650326204881677726166157275749740559027089354938495611084169640059511211674148227116820991288)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [138898899244985975697796501861678407067053492975083584410830487804690534981295669756185706212381277196,15421794621538114745077752430330816609737501523685825556675490527913766526974989286554,2562385146779015748087306829305798470852884879263105074944232046784344117002920622845035789263296850099485080411602795675,38182514126314935581342023280672720783313224852479996983466839171881652801719670181943753507296442611546531675616,127615705311688316764977675767245094369,2582562669242502894328731777273562640872888438014666144503898621183999395491307184715370870236919230911113209557305900538,69453588510943373559467479975818371746465782314527501446014389027495695759262938051333770999723310590,221990000596289841196415045717192916479]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 2902677174211243352007374410305407834389655164948859732029462897381937131789625539854604084614813148242014743051042225994697595730146245597610884094076729092448878619037780848986560113686825463000221144357574764473476071993265375652220976699434789395202402905569980967624363798353720659517772395737348955973558124102452433278959442946277197364571626172691004208611864473007334218974225878490056454038519530390638704046164025233669984850761317870258707548823618420145655844511660705191391602678464125915574829250077261231600403277961044044380187499763632943266815923855349981563992483547177029211083336490311278852791950603029401883387725503550498823028032050811428210353322785282740920578495525081944039204311033498521353866961779449358166045324270760885730238578120007709047880194898305010968814042971599660487592249991053919499189335202940349895715530867088158233412918110221259716865412286231549198626897744202314938816285683627250389704757977156787514030080731805212684756825263357494215730209509758741907851054743048378024475301962264350362856509616030282494764635169406522609476753063279628640932514370442156855495524710363684871099984722413279110959865373720450303853258230675022322565715933321070501056548861730539415043418739669123909839991447204907909718039525886745508741119920109003221160522413741827323107622432721254711631959316611229801244731114624024021108158376821744315191552891374181502050895770647653772462781459149501911963442363706142804240955366729630998225567197747200497522706360794673113377792228964588125930978946020906516208374128224404575431343401790613216352006109408196240198394948022628712646648591038089464082393296102567647906242055418582694315522492003038180115529341637834885381112806505748074849760440559703993824382265705345225768566042973997222745461499568353906361903055685354367767413405729976241066751522909199511033045509371437447208345194455584388439113022516897637759333336924372376118828327763253595896890475808167094676288646078744154561765631706146997426892589602375981676407003799827391724493568060404691163751333492749846208825537547956662029382788419047694100845367216592232425419470305800387225602453649488234543187796284039301131684084773894885087128097005015941913093886771750929624525759482682780082830397916486870164350104064323016960744302061537527345144879326960454482878435180948266531659246079977587204823275707319690794588391316676707802813051468419530840169087609483906221353602270756948119467717188005175751545733573162864361899103248675587609830354107905337651538521664606308360989175761388107570297138060611372099436671383948592267758230620876941325765731542473263213914545512103166918814659417578078401564857715853240520940096311024566692458934130013160318743985584663594694367818909013718190655972137549792)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2972662059688736639185909114981876832832259151809939068118013114140650044507837133964007209214127262256147407820062947186941739777543,8478221253777267206093353429178288102173041760657167800233047123451289101235228806031003088961349,38182514079275921193659092694267536129046537694284685238235211569883150620830954194845977690424556401866383638342,33103358709661776707162689344651080,276204886371946577192519672938131967074126359082039036192918414825383754106473946778221606068796574003280550356525096919462166350,22897682485740776038639434364766515210963045217311460248724258329116851758983886955168359299219370500451497960519317346314643259202322268,8478221253777267206093353429178288102173041760657167354109252795424125962212583478685605262638952,46299132343063493449484603308764368860729036194214116665715592837715926922803058032939965841096280481803404427113,4150215566042117790752517689747940570670936865830351798016039348176520306318819178,15421794621538114745077752430330816604622067365280694861060582628703648956822470115181,2562385147831272917582767649971948613280038339627809580503176355550055371963992971625319458281386240141161010598588301184,8478221253777267280208432614235641082332248817691710855938814791500635690190891825283548884090753,568963797081648111225378826582659368001548763982262424531019039972729839499942147691432370455412889206658,126335341539640237206505631289241874060642597947230495699908738320930793509997429571829636,1034939117892732813243817557272740246528524090214880550435412195223462853344203426879066193803,4697654129345482377974670756500638017018303787391774999319735370516257239691155986076238181319978373655674772,2351395859370852429711668191668777441553505034902985866940240179540397540170128542944832809925737239238682300084895816698088552251298,1034939119167624134054273520114429381636545809091973923459545903388593936759829104758374907813,8478221253777267206093353429178288099561669350042226947423396666071086103891358936437327638151124,2308629781919687460692981848992886109257686,20991059131031533011506959977222365145944833307995639314682695267340179805636996101854100365337820728149296356665507954409471]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 4353591385960752799498392987467382911113960322479379615918894665919408461365764226042335540733062745158323073969625313944232648198770343350386272196883879163510651668932904362871395809399010415843763177953490623736256356612018562547276827757751643756018030228779706391259540264793200531963151284817437391869221909945601999772719929706315501518949183246345641116665578926762337349077923031966578877226996984774621681761694708168053017220442478181544137640130766943216562299518074597579716388878739925994628980418816764084905024177139913124993793356256927182353104570811801468509604507045100521378545454864095454562956274498684646033161425036355378535525723870069109850497808257484195123417873845038504483991139738345952473786408368514407712868384836945600256199861343776114618745794064582826378413705082448384599564676573260644678232967184275781599168287939853405432502648569785163086499424598731443596827780367310442048132463932185231579371159978287328778709889226797194516966476256324569314329457557273260542082059568201214843182808309876550946380401247412251142689198135201511301110494451428083141341881656513263615809391022687850063409941281911940290996185050470179365166643407677851846182066247785939833875683538886318423454211848759263188801118650633279535384296793529184540404014609508500873086936191938644448468298056185923669651877053496301660930002158032959994667605137651781494107996953238925573930645081341782029714324250619767041335470769159983856989493144375312971397518482098051168281591903734629757775793694788134108785711982698193545413128616707683813342629519870042555419548445964939804106160866913054915686654199189881609127869068199036036744254856347261043463504740952779318181071924094790871316111577121077571334884703747162522830968144785092172083798545275872774070810357850000914879438703389729041414282827543675396078343330547972687527914973523588161448666132894904636694912356324403654515692705126097752456825695457657661699338835823434131066285799131982940334742879718458404499824352856161692193871005913117589140537245087234297244065493516208209677990541006068837056331987399928579144410058741671921899771737833973488602214025715527824159256281194401356379153419130903552734246839576148289634644767282786646740935938182566484062647623417094800417954715556024209934856021509867963185390121531630045558099021270167964480504640588920741504215536010726803374804781825212800117117971718916933994851290620483059996214795818047611736019979296961815379832819908418196274293198025272423497783108146395760587835215775068694903756128901805816437244905271168905943593361021028179898948800616118163691354530551224352079429562444121888502707255876392740343935391398489554436609694519901131114822789132508570127739575068830194533785489017190992168698605006481276973327492196121340278838999038588897764365981)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [126335341539640235991676947909270049625063975856341340676713147798522390598373532999205190,1499384813923721399729567703617211596583505801714074722790991879595466779341391723079248494922,6752628889272553057209172994184850008000289186113982502570013549154667303586908166784404855729544997044863367,824295518710028449366354125261277348149397576280405678931009623047951118684950482707375225474118020350379,1408686132440353328575019007962641603939950815729898761675096219075379360771143212773624230917896655009076644845052484459336254472703]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2564111699922669595257724487948510639503655318606051107150125106091728635341800677595796278251828907861862644295636409655219504300509723271339754514531603964390355405216738235511991888627999502806579291270283091000876282590281196942238004461297446622103256145628045600881013505661513072812640982236179840743468172490592554384536043228433490521340077575229598819220238352018966557223318898334836891848934690327246026959476037043836976752149593159609534498201859829203137600464893664807720516298722992338734793196424292401257543318027487954825323781443070261682910133349359922268927004687930407717005509182623053212581004339261303319202216749848151422152789225636887593060262356554488798529957177469543167444416541412966158541503940543498559846646542160564619767222845144836088660853139417637163418883387401909430256701884045943365952919102396841539921457243020774076930436780360733446653473595236427883990928445025601999614177864975147498690153559921861854303579090281466406670114380471414705789044278590859605308648851571200602089786214534877744350935539157394669200340336862707960584378878491907040637850212902158151270090198128467448675312726572528333176414125179708691231110000340757718092506454326130113011144850195405977550219283415900281523674502056614214214899527007400891860962803220985930665580172814845549478295342474142106215926164512571947094954409753924149809558801686839946836834246997526498263804862045234159516484808592659460805266554409477890316649342392626832287776535587483144391119135478184520541561619969903786736291052266681556183930799982354874861559616531785958965554684150658769344603476605548944402623218759343225438970107112805313398852550057407150346986160677899179622353626720472755454733123154815140036882333041165341542153433764600619484907925129204005873610913338988067237301296230124793561486167579868625668019455524510124733705712584147777519499849223784796027810326243868500273698611930443613800379021251500995882571707522919162052801296580504399787599978966190633781840293472929177413654017522100910454977500731256872106081228651525426577213779186008756035291287570979974987685850109369255487763160781438859101335489535717417973429812593313176171243800551624666018340292732421093513466759332373901516793210881383878056611733622059754225447607839809642768860946061465363419478218512665280197448453897014467623120187561521541275820933362966488676820251568528284499363485370739404134912672969517630201750856721702824092850489542106402894959097993119789829078691905473218503411333527235945711069463405409818067886073073271676841193259304074010255453476222687814934216927421598934601763277938214345620807086439365396153219190824821638438114860027566081134149156846957964344686222034890535392577653245253193184614506359469820)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1882543288761976897592499075968117261306404707674811129105008208325052013274579828]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 373 s25 16896 (Replay.Compact.unpack 373 16896 149381339911281685964959585447953008020590505853526818780853069005265626982205920502747953159886029549699751870530667734875852926119290131172943612210352361571824908112772062152275305699454288485381894104288023958406362566879935503762076805812956061214783779539386334445767439436951961446032925422932436655603608045938373765623829527781106871766644781634633045017789584406059521453028526346204881017415021176499152659485418725127170943160021432865786071273775862781916207329699432395308411979385017513433085029646106546594645686113288504680647238979253221349530522687207245431793398957081059312666166809380703672997561922918773661259943841442909415669432792240201447058681215813387405960090735622380792605985803554555082877071016150861623582884618387522684647622476203494032456185361347171542953552617954293594539120986790399286117637304546774905202656084527295801200368808837447707439126739394706169826734738265150261394183758806080397952429512068911280269989011972280569463921698619261488643018526720160071965114961304130637680616309079647556353721238578147651467617325920531860048775954408924739176386828655588999972082088434174634154172595351170237940015656602968806755678578839884543745545293109055321626513934396732501705328756010138358636315971987313359425383981043017217662789338796033014392036313969262016420103473999160856846067739240184252318367312356976621179598960998354390638483313917233886769445256123851897187561813225658243034672942823404153160091705840299440630054852885920801045936455177316968591427709019762363673526664298718825377295532664032618536409136552994515745945026055496197812544747313668932225691849277093486039580689676034050561833988601284974826698028244655580501875943027885992592089494602507407908784427295918106686297858143193104558464682182413868963909706713805893777917609781638862041274472485184142139611642064099000132999700894266002075042462735711010708853057177368473950405961360310801614735330340949308059475495491831095457116577828449251609724966250801948553970968)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634391880183494429748152195695234651075542237226940210872328 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))) 17268
  rw [show get s26 17268 = 32566525367594646634391880183494429748152195695234651075542237226940210872328 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634391880183494429748152195695234651075542237226940210872328)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b36 : f 36 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634391880183494429748152195695234651075542237226940210872328 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634391880183494429748152195695234651075542237226940210872328 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=64 ∨ z.val=73 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b49,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have b32 : total t p u 32 = false := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j6.mpr trivial)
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
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b49 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127
