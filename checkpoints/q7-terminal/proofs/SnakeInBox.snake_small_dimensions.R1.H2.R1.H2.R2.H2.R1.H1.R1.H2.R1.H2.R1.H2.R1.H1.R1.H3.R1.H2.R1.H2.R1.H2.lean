import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (.fork (leaf 4399639) (leaf 643768717489364360317315907589)) (.fork (leaf 4342021) (leaf 21441080778755))) (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39035280089091)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 42334217674757)) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4309263) (.fork (leaf 4342031) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 47832446984199))) (.fork (.fork (leaf 48930482233367) (leaf 693292364427837482149534138376)) (.fork (leaf 35737953378329) (.fork (leaf 4342041) (leaf 698225385127853240133640929290)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 4374811) (leaf 34636831121435)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 29140078338053)) (.fork (leaf 30239724199943) (leaf 727958917284660587363893002246))) (.fork (.fork (leaf 4210983) (leaf 95111849812011)) (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4292911) (leaf 4374831))) (.fork (.fork (leaf 35737416622125) (leaf 62125695688749)) (.fork (leaf 62126769446957) (.fork (leaf 32439284441139) (leaf 31339772813363)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 66528305684533) (leaf 4243765))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 4210999) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4358455) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 67624193450011) (leaf 35738222026797))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823216705591) (.fork (leaf 69823216672815) (leaf 35738356260897)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 55531042086981))) (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 51132995575877) (.fork (leaf 4342085) (leaf 807196751205625974773244248070)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 50033081294923)) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 822053845287203943693542785036))))) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4342093)) (.fork (leaf 52232238784527) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953849358)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879))) (.fork (.fork (leaf 69826438225999) (leaf 4211023)) (.fork (leaf 62127843434573) (.fork (leaf 831958574674898568059919335440) (leaf 831958574084535202057401466896))))) (.fork (.fork (.fork (leaf 4227409) (leaf 4342097)) (.fork (leaf 50033618231379) (leaf 48934106603603))) (.fork (.fork (leaf 46734814781461) (leaf 841863304062557166928214392852)) (.fork (leaf 66528305946709) (.fork (leaf 4342101) (leaf 846815668756404478286534066198)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 4211031) (leaf 4342103)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 51133398212635)) (.fork (leaf 67626206978075) (leaf 52232909905947))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725718605901)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 861672762837928402911926845468))) (.fork (.fork (leaf 4227421) (leaf 4391261)) (.fork (leaf 69825364451415) (.fork (leaf 69825364418639) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 4366867) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 61029942616163)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 56631493189671) (leaf 66528037642343))) (.fork (.fork (leaf 66528037642341) (leaf 70926621089897)) (.fork (leaf 61030076801099) (.fork (leaf 67627146567755) (leaf 62129722712109))))) (.fork (.fork (.fork (leaf 68726792478765) (leaf 59930564993069)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 69826572574827) (leaf 62129856929839)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (.fork (leaf 62129856700463) (leaf 69826438291535)) (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 70927023743087))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 64329148555315) (.fork (leaf 67627683438675) (leaf 68727597867123))))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 921101138278638931019851006004) (leaf 4243829)) (.fork (leaf 4325749) (leaf 69827109511283))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 70927023808631)) (.fork (leaf 66528440295513) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483))))) (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 68727732002907) (leaf 137997098901595))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403))) (.fork (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243663423)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 4292991)) (.fork (leaf 4358527) (.fork (leaf 4391295) (leaf 70927023841401)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841345)) (.fork (leaf 70927023808625) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743041) (leaf 70926889590897)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525313) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 108311358775427)) (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (leaf 4473223))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 970605443289509498214958530568) (leaf 128106594902153))) (.fork (.fork (leaf 4424073) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113811198713999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823)) (.fork (leaf 4456847) (leaf 4489615))) (.fork (.fork (leaf 79724190736521) (leaf 114908697059465)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516339626117) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724))))) (.fork (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 4424085)) (.fork (leaf 4522389) (leaf 118209782145159))) (.fork (.fork (leaf 87421711769627) (leaf 120407060602907)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121508719730843) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4522397) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 123705863954577) (leaf 123705863938193))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 94, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127004935774343)) (.fork (leaf 127005338427527) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))))) (.fork (.fork (.fork (leaf 4571559) (leaf 101716168335525)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (leaf 4506025))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 97318390292525))))) (.fork (.fork (.fork (leaf 95119232770093) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))) (.fork (.fork (leaf 4555181) (leaf 105015105904807)) (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 96218475782191) (leaf 131404458745999)) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)) (.fork (leaf 97318524526761) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 132503030833297) (leaf 102816619602099))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 105015777091735)) (.fork (leaf 135801968418983) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)) (.fork (leaf 1084509830362490931464203714710) (.fork (leaf 136905775063223) (leaf 101717107974313))))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 136901614297257)) (.fork (leaf 136901614280873) (leaf 1089462195056333739222426124344))) (.fork (.fork (leaf 1089462195056333739223231430712) (leaf 4473273)) (.fork (leaf 4522425) (.fork (leaf 105016045559963) (leaf 138001528610971)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 95, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 139100906021037)) (.fork (leaf 139100905971885) (leaf 139100905906333))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4596271) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501)) (.fork (leaf 119311307448517) (leaf 4424133))) (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)) (.fork (leaf 1124119076801860423673539772486) (leaf 119311441666247))) (.fork (.fork (leaf 4456903) (leaf 4587975)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128107668906181)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119310502109321) (leaf 128106595131529)) (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 123709622460617) (leaf 132506789224649)) (.fork (leaf 136904835801289) (leaf 4424137))) (.fork (.fork (leaf 4473289) (leaf 4538825)) (.fork (leaf 4587977) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (leaf 4440525))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (.fork (leaf 122609439695047) (leaf 113813078204559)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 122609439662223) (leaf 131406606491791))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (leaf 123710025113807) (leaf 4407759)) (.fork (leaf 123709085573325) (leaf 114912858316945))) (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132506252353741))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 141303419248849)) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 122609976631495)) (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 119311441764553)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 122610379350171) (.fork (leaf 121510733373595) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 123709890977997) (leaf 139103322218715))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 139103322218653)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 1178595087880760525202285363292)) (.fork (leaf 141304224555229) (leaf 4440541))) (.fork (.fork (leaf 4587997) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (leaf 123710025212121))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))))) (.fork (.fork (.fork (leaf 129208120270947) (leaf 127008828317795)) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805726941411)) (.fork (leaf 131407143526567) (leaf 135805190037671))) (.fork (.fork (leaf 127008828350631) (leaf 132506789404873)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1208304440340565946931072008296) (leaf 1208304440598833875863278518376)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639725) (leaf 130307900154029))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590573))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090799)) (.fork (leaf 132507191861423) (.fork (leaf 131407411798191) (leaf 131407143362735)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742)) (.fork (leaf 4407791) (leaf 4456943))) (.fork (.fork (leaf 4506095) (leaf 141303419363565)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005018599603)) (.fork (leaf 139104933028083) (leaf 136905641320661))) (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)) (.fork (leaf 141304224751861) (leaf 4473333))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 136905775440055) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4424185) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4588025))))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163771))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 139105067180253) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4522493)) (.fork (leaf 4555261) (leaf 4432411))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224686305) (.fork (leaf 141303956250849) (leaf 1267728283084220674327277207680))))) (.fork (.fork (.fork (leaf 4489729) (leaf 4522497)) (.fork (leaf 4588033) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (leaf 1679437))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))))) (.fork (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 138000991215671) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 12080734260) (leaf 13422362635)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 19 0 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (leaf 13825564750))) (.fork (.fork (leaf 14227767307) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16912572540) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664225296) (leaf 13087408144)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 13422977096) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912638076) (leaf 92369177608216)) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 100065759117336) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (.fork (leaf 11678277678) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 19 0 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 35 0 (by decide))⟩,⟨(jointC h 11 0 37 0 (by decide)),⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 59 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩,⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (leaf 16107044899))) (.fork (.fork (leaf 16107462768) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (leaf 113260972589096))) (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩,⟨(jointC h 19 0 37 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩,⟨(jointC h 19 0 55 0 (by decide)),⟨(jointC h 19 0 59 0 (by decide)),(jointC h 19 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 131953475846196)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (.fork (leaf 117659958689846) (leaf 131953610063926)) (.fork (leaf 136351656640566) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16913031292) (leaf 112163608428616)) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 131955086458956) (leaf 136353133035596)) (.fork (leaf 138552156323916) (leaf 116562057658446))) (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 131955623329876)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 38 0 59 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 138555109113976) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 3022859) (leaf 3022987))))) (.fork (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3481739))) (.fork (.fork (leaf 3743883) (leaf 3776523)) (.fork (leaf 3776651) (.fork (leaf 3940491) (leaf 4071563)))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137099) (leaf 20335165456)) (.fork (leaf 20737818640) (leaf 20872036368))) (.fork (.fork (leaf 21543125008) (leaf 22482649104)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848))))) (.fork (.fork (.fork (leaf 25703874576) (leaf 28522446864)) (.fork (leaf 28925100048) (leaf 30669930512))) (.fork (.fork (leaf 30938365968) (leaf 31475236880)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 38 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩,⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 41 1 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 3088531) (leaf 3121299))) (.fork (.fork (leaf 3137683) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435))))) (.fork (.fork (.fork (leaf 3842195) (leaf 3940499)) (.fork (leaf 4071571) (leaf 4137107))) (.fork (.fork (leaf 20335231000) (leaf 21543190552)) (.fork (leaf 24764416024) (.fork (leaf 26911899672) (leaf 28522512408)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩,⟨(endpointC h 11 0 55 0 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925165592) (leaf 33354350616)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3088419) (.fork (leaf 3285027) (leaf 3285155))))) (.fork (.fork (.fork (leaf 3481763) (leaf 3743907)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 4137123) (.fork (leaf 20335362088) (leaf 20872233000)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 19 0 22 0 (by decide)),(endpointC h 19 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543321640) (leaf 22348628008)) (.fork (leaf 23019716648) (leaf 24764547112))) (.fork (.fork (leaf 25301418024) (leaf 25704071208)) (.fork (leaf 26912030760) (.fork (leaf 28925296680) (leaf 29327949864))))) (.fork (.fork (.fork (leaf 30670127144) (leaf 30938562600)) (.fork (leaf 31072780328) (leaf 32280739880))) (.fork (.fork (leaf 33354481704) (leaf 33891352616)) (.fork (leaf 21543370798) (.fork (leaf 24764596270) (leaf 25301467182)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩,⟨(endpointC h 19 0 42 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 62 0 (by decide))⟩,⟨(endpointC h 19 0 7 1 (by decide)),⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 35 1 (by decide)),(endpointC h 19 0 37 1 (by decide))⟩,⟨(endpointC h 19 0 38 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 59 1 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30938611758) (leaf 32280789038))) (.fork (.fork (leaf 33354530862) (leaf 21543419956)) (.fork (leaf 24764645428) (.fork (leaf 26912129076) (leaf 28522741812))))) (.fork (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 33354580020) (leaf 21543436342))) (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 26912145462) (.fork (leaf 30938677302) (leaf 32280854582)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 2547779)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2809923) (.fork (leaf 3022915) (leaf 3023043))))) (.fork (.fork (.fork (leaf 3088451) (leaf 3121219)) (.fork (leaf 3285059) (leaf 3285187))) (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3743811) (.fork (leaf 3743939) (leaf 3776579)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 32 0 26 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 42 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 0 35 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776707) (leaf 3792963)) (.fork (leaf 3940419) (leaf 3940547))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (.fork (leaf 18859229256) (leaf 20335624264))))) (.fork (.fork (.fork (leaf 20872495176) (leaf 21543583816)) (.fork (leaf 22348890184) (leaf 24764809288))) (.fork (.fork (leaf 25301680200) (leaf 26912292936)) (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 29328212040)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 38 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 26 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 37 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩,⟨(endpointC h 35 0 19 1 (by decide)),⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938824776) (leaf 31073042504)) (.fork (leaf 32281002056) (leaf 33354743880))) (.fork (.fork (leaf 33891614792) (leaf 34160050248)) (.fork (leaf 21543616588) (.fork (leaf 24764842060) (leaf 25704366156))))) (.fork (.fork (.fork (leaf 26912325708) (leaf 28522938444)) (.fork (leaf 28925591628) (leaf 30670422092))) (.fork (.fork (leaf 32281034828) (leaf 33354776652)) (.fork (leaf 33891647564) (.fork (leaf 20335673422) (leaf 20872544334)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 38 1 (by decide))⟩,⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩,⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 47 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543632974) (leaf 22348939342)) (.fork (leaf 24764858446) (leaf 25301729358))) (.fork (.fork (leaf 25570164814) (leaf 25704382542)) (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 28925608014))))) (.fork (.fork (.fork (leaf 30670438478) (leaf 30938873934)) (.fork (leaf 32281051214) (leaf 33354793038))) (.fork (.fork (leaf 21543682132) (leaf 24764907604)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 30938923092)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩,⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 62 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 61 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354842196) (leaf 21543698518)) (.fork (leaf 24764923990) (leaf 26912407638))) (.fork (.fork (leaf 30938939478) (leaf 20335951984)) (.fork (leaf 20738605168) (.fork (leaf 20872822896) (leaf 21543911536))))) (.fork (.fork (.fork (leaf 22349217904) (leaf 25302007920)) (.fork (leaf 25704661104) (leaf 26912620656))) (.fork (.fork (leaf 28523233392) (leaf 30670717040)) (.fork (leaf 30939152496) (.fork (leaf 31476023408) (leaf 32281329776)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 26 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 62 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33355071600) (leaf 33891942512)) (.fork (leaf 20336017528) (leaf 21543977080))) (.fork (.fork (leaf 24765202552) (leaf 26912686200)) (.fork (leaf 28523298936) (.fork (leaf 30939218040) (leaf 32281395320))))) (.fork (.fork (.fork (leaf 33355137144) (leaf 20336050300)) (.fork (leaf 21544009852) (leaf 24765235324))) (.fork (.fork (leaf 26912718972) (leaf 28523331708)) (.fork (leaf 30939250812) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩,⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 19 1 (by decide)),⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (.fork (leaf 4399639) (leaf 643768717489364360317315907589)) (.fork (leaf 4342021) (leaf 21441080778755))) (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39035280089091)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 42334217674757)) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4309263) (.fork (leaf 4342031) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 47830433718279)) (.fork (leaf 47832447000599) (leaf 47832446984199))) (.fork (.fork (leaf 48930482233367) (leaf 693292364427837482149534138376)) (.fork (leaf 35737953378329) (.fork (leaf 4342041) (leaf 698225385127853240133640929290))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 4374811) (leaf 34636831121435)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 29140078338053)) (.fork (leaf 30239724199943) (leaf 727958917284660587363893002246))) (.fork (.fork (leaf 4210983) (leaf 95111849812011)) (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613)))))) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4292911) (leaf 4374831))) (.fork (.fork (leaf 35737416622125) (leaf 62125695688749)) (.fork (leaf 62126769446957) (.fork (leaf 32439284441139) (leaf 31339772813363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 66528305684533) (leaf 4243765))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 4210999) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4358455) (leaf 35737953558581)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 67624193450011) (leaf 35738222026797))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823216705591) (.fork (leaf 69823216672815) (leaf 35738356260897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 55531042086981))) (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 51132995575877) (.fork (leaf 4342085) (leaf 807196751205625974773244248070)))))) (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 50033081294923)) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 822053845287203943693542785036))))) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4342093)) (.fork (leaf 52232238784527) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953849358))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879))) (.fork (.fork (leaf 69826438225999) (leaf 4211023)) (.fork (leaf 62127843434573) (.fork (leaf 831958574674898568059919335440) (leaf 831958574084535202057401466896))))) (.fork (.fork (.fork (leaf 4227409) (leaf 4342097)) (.fork (leaf 50033618231379) (leaf 48934106603603))) (.fork (.fork (leaf 46734814781461) (leaf 841863304062557166928214392852)) (.fork (leaf 66528305946709) (.fork (leaf 4342101) (leaf 846815668756404478286534066198)))))) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 4211031) (leaf 4342103)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 51133398212635)) (.fork (leaf 67626206978075) (leaf 52232909905947))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725718605901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 861672762837928402911926845468))) (.fork (.fork (leaf 4227421) (leaf 4391261)) (.fork (leaf 69825364451415) (.fork (leaf 69825364418639) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 4366867) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 61029942616163)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 56631493189671) (leaf 66528037642343))) (.fork (.fork (leaf 66528037642341) (leaf 70926621089897)) (.fork (leaf 61030076801099) (.fork (leaf 67627146567755) (leaf 62129722712109))))) (.fork (.fork (.fork (leaf 68726792478765) (leaf 59930564993069)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 69826572574827) (leaf 62129856929839)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (.fork (leaf 62129856700463) (leaf 69826438291535)) (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 70927023743087))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209)))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 64329148555315) (.fork (leaf 67627683438675) (leaf 68727597867123))))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 921101138278638931019851006004) (leaf 4243829)) (.fork (leaf 4325749) (leaf 69827109511283))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 70927023808631)) (.fork (leaf 66528440295513) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483))))) (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 68727732002907) (leaf 137997098901595))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403))) (.fork (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243663423)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))) (.fork (.fork (leaf 4235779) (leaf 4292991)) (.fork (leaf 4358527) (.fork (leaf 4391295) (leaf 70927023841401)))))) (.fork (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841345)) (.fork (leaf 70927023808625) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743041) (leaf 70926889590897)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525313) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 108311358775427)) (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (leaf 4473223))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205)))))) (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 970605443289509498214958530568) (leaf 128106594902153))) (.fork (.fork (leaf 4424073) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113811198713999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823)) (.fork (leaf 4456847) (leaf 4489615))) (.fork (.fork (leaf 79724190736521) (leaf 114908697059465)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 99516339626117) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724))))) (.fork (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 4424085)) (.fork (leaf 4522389) (leaf 118209782145159))) (.fork (.fork (leaf 87421711769627) (leaf 120407060602907)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121508719730843) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4522397) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 123705863954577) (leaf 123705863938193))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127004935774343)) (.fork (leaf 127005338427527) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))))) (.fork (.fork (.fork (leaf 4571559) (leaf 101716168335525)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (leaf 4506025))) (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 97318390292525))))) (.fork (.fork (.fork (leaf 95119232770093) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))))) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))) (.fork (.fork (leaf 4555181) (leaf 105015105904807)) (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 96218475782191) (leaf 131404458745999)) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 4407727)) (.fork (leaf 97318524526761) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 132503030833297) (leaf 102816619602099))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 105015777091735)) (.fork (leaf 135801968418983) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)) (.fork (leaf 1084509830362490931464203714710) (.fork (leaf 136905775063223) (leaf 101717107974313))))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 136901614297257)) (.fork (leaf 136901614280873) (leaf 1089462195056333739222426124344))) (.fork (.fork (leaf 1089462195056333739223231430712) (leaf 4473273)) (.fork (leaf 4522425) (.fork (leaf 105016045559963) (leaf 138001528610971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 139100906021037)) (.fork (leaf 139100905971885) (leaf 139100905906333))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4596271) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)))))) (.fork (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 114912724066501)) (.fork (leaf 119311307448517) (leaf 4424133))) (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)) (.fork (leaf 1124119076801860423673539772486) (leaf 119311441666247))) (.fork (.fork (leaf 4456903) (leaf 4587975)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128107668906181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119310502109321) (leaf 128106595131529)) (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 123709622460617) (leaf 132506789224649)) (.fork (leaf 136904835801289) (leaf 4424137))) (.fork (.fork (leaf 4473289) (leaf 4538825)) (.fork (leaf 4587977) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))))) (.fork (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (leaf 4440525))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (.fork (leaf 122609439695047) (leaf 113813078204559))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 122609439662223) (leaf 131406606491791))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (leaf 123710025113807) (leaf 4407759)) (.fork (leaf 123709085573325) (leaf 114912858316945))) (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265)))))) (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132506252353741))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 141303419248849)) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 122609976631495)) (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 119311441764553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 122610379350171) (.fork (leaf 121510733373595) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 123709890977997) (leaf 139103322218715))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 139103322218653)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 1178595087880760525202285363292)) (.fork (leaf 141304224555229) (leaf 4440541))) (.fork (.fork (leaf 4587997) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (leaf 123710025212121))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))))) (.fork (.fork (.fork (leaf 129208120270947) (leaf 127008828317795)) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003)))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805726941411)) (.fork (leaf 131407143526567) (leaf 135805190037671))) (.fork (.fork (leaf 127008828350631) (leaf 132506789404873)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1208304440340565946931072008296) (leaf 1208304440598833875863278518376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639725) (leaf 130307900154029))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590573))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090799)) (.fork (leaf 132507191861423) (.fork (leaf 131407411798191) (leaf 131407143362735)))))) (.fork (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742)) (.fork (leaf 4407791) (leaf 4456943))) (.fork (.fork (leaf 4506095) (leaf 141303419363565)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005018599603)) (.fork (leaf 139104933028083) (leaf 136905641320661))) (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)) (.fork (leaf 141304224751861) (leaf 4473333))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 136905775440055) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))))) (.fork (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4424185) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4588025))))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163771))) (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 139105067180253) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4522493)) (.fork (leaf 4555261) (leaf 4432411))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224686305) (.fork (leaf 141303956250849) (leaf 1267728283084220674327277207680))))) (.fork (.fork (.fork (leaf 4489729) (leaf 4522497)) (.fork (leaf 4588033) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (leaf 1679437))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))))) (.fork (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 138000991215671) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 12080734260) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (leaf 13825564750))) (.fork (.fork (leaf 14227767307) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16912572540) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664225296) (leaf 13087408144))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 13422977096) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616)))))) (.fork (.fork (.fork (.fork (leaf 16912638076) (leaf 92369177608216)) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 100065759117336) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (.fork (leaf 11678277678) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (leaf 16107044899))) (.fork (.fork (leaf 16107462768) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (leaf 113260972589096))) (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776)))))) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 131953475846196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (.fork (leaf 117659958689846) (leaf 131953610063926)) (.fork (leaf 136351656640566) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379)))))) (.fork (.fork (.fork (.fork (leaf 16913031292) (leaf 112163608428616)) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 131955086458956) (leaf 136353133035596)) (.fork (leaf 138552156323916) (leaf 116562057658446))) (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 131955623329876)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 138555109113976) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 3022859) (leaf 3022987))))) (.fork (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3481739))) (.fork (.fork (leaf 3743883) (leaf 3776523)) (.fork (leaf 3776651) (.fork (leaf 3940491) (leaf 4071563)))))) (.fork (.fork (.fork (.fork (leaf 4137099) (leaf 20335165456)) (.fork (leaf 20737818640) (leaf 20872036368))) (.fork (.fork (leaf 21543125008) (leaf 22482649104)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848))))) (.fork (.fork (.fork (leaf 25703874576) (leaf 28522446864)) (.fork (leaf 28925100048) (leaf 30669930512))) (.fork (.fork (leaf 30938365968) (leaf 31475236880)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 3088531) (leaf 3121299))) (.fork (.fork (leaf 3137683) (leaf 3285139)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3596435))))) (.fork (.fork (.fork (leaf 3842195) (leaf 3940499)) (.fork (leaf 4071571) (leaf 4137107))) (.fork (.fork (leaf 20335231000) (leaf 21543190552)) (.fork (leaf 24764416024) (.fork (leaf 26911899672) (leaf 28522512408)))))) (.fork (.fork (.fork (.fork (leaf 28925165592) (leaf 33354350616)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3088419) (.fork (leaf 3285027) (leaf 3285155))))) (.fork (.fork (.fork (leaf 3481763) (leaf 3743907)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 4137123) (.fork (leaf 20335362088) (leaf 20872233000))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21543321640) (leaf 22348628008)) (.fork (leaf 23019716648) (leaf 24764547112))) (.fork (.fork (leaf 25301418024) (leaf 25704071208)) (.fork (leaf 26912030760) (.fork (leaf 28925296680) (leaf 29327949864))))) (.fork (.fork (.fork (leaf 30670127144) (leaf 30938562600)) (.fork (leaf 31072780328) (leaf 32280739880))) (.fork (.fork (leaf 33354481704) (leaf 33891352616)) (.fork (leaf 21543370798) (.fork (leaf 24764596270) (leaf 25301467182)))))) (.fork (.fork (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30938611758) (leaf 32280789038))) (.fork (.fork (leaf 33354530862) (leaf 21543419956)) (.fork (leaf 24764645428) (.fork (leaf 26912129076) (leaf 28522741812))))) (.fork (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 33354580020) (leaf 21543436342))) (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 26912145462) (.fork (leaf 30938677302) (leaf 32280854582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 2547779)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2809923) (.fork (leaf 3022915) (leaf 3023043))))) (.fork (.fork (.fork (leaf 3088451) (leaf 3121219)) (.fork (leaf 3285059) (leaf 3285187))) (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3743811) (.fork (leaf 3743939) (leaf 3776579)))))) (.fork (.fork (.fork (.fork (leaf 3776707) (leaf 3792963)) (.fork (leaf 3940419) (leaf 3940547))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137155) (.fork (leaf 18859229256) (leaf 20335624264))))) (.fork (.fork (.fork (leaf 20872495176) (leaf 21543583816)) (.fork (leaf 22348890184) (leaf 24764809288))) (.fork (.fork (leaf 25301680200) (leaf 26912292936)) (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 29328212040)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30938824776) (leaf 31073042504)) (.fork (leaf 32281002056) (leaf 33354743880))) (.fork (.fork (leaf 33891614792) (leaf 34160050248)) (.fork (leaf 21543616588) (.fork (leaf 24764842060) (leaf 25704366156))))) (.fork (.fork (.fork (leaf 26912325708) (leaf 28522938444)) (.fork (leaf 28925591628) (leaf 30670422092))) (.fork (.fork (leaf 32281034828) (leaf 33354776652)) (.fork (leaf 33891647564) (.fork (leaf 20335673422) (leaf 20872544334)))))) (.fork (.fork (.fork (.fork (leaf 21543632974) (leaf 22348939342)) (.fork (leaf 24764858446) (leaf 25301729358))) (.fork (.fork (leaf 25570164814) (leaf 25704382542)) (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 28925608014))))) (.fork (.fork (.fork (leaf 30670438478) (leaf 30938873934)) (.fork (leaf 32281051214) (leaf 33354793038))) (.fork (.fork (leaf 21543682132) (leaf 24764907604)) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 30938923092))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354842196) (leaf 21543698518)) (.fork (leaf 24764923990) (leaf 26912407638))) (.fork (.fork (leaf 30938939478) (leaf 20335951984)) (.fork (leaf 20738605168) (.fork (leaf 20872822896) (leaf 21543911536))))) (.fork (.fork (.fork (leaf 22349217904) (leaf 25302007920)) (.fork (leaf 25704661104) (leaf 26912620656))) (.fork (.fork (leaf 28523233392) (leaf 30670717040)) (.fork (leaf 30939152496) (.fork (leaf 31476023408) (leaf 32281329776)))))) (.fork (.fork (.fork (.fork (leaf 33355071600) (leaf 33891942512)) (.fork (leaf 20336017528) (leaf 21543977080))) (.fork (.fork (leaf 24765202552) (leaf 26912686200)) (.fork (leaf 28523298936) (.fork (leaf 30939218040) (leaf 32281395320))))) (.fork (.fork (.fork (leaf 33355137144) (leaf 20336050300)) (.fork (leaf 21544009852) (leaf 24765235324))) (.fork (.fork (leaf 26912718972) (leaf 28523331708)) (.fork (leaf 30939250812) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159004980933183323050757386932226,37192959956870736809991,29856974738307892275596510602104841,244597423605448176702958263867608043539,186104251986542214890497126556064026644,244597423605448176703030374238472605718,337644682622688423273183280481670402074,1644360053834124907879560590187592116539420,3644649027684030516660369002529,305741587804228498985678562294759821346,204715715923834479875035254791665913893,2795589178279578608743152335584827031729545696354209435689,43567507215594198805125342282715179,42512821916204311943080085215842348,206045106109574001498458168018311352365,4536095224758256227553485590574,32886730854116157514563312765433374896712696565810,40161567950068951842328705229721654,334986226631124635566015799560618381367,149555675062923970888647264845774360640,43567269502090665129625028923592772,4753999269073820604872522731589,22717804196366732980586532435136583,334986226631124635566015735788138664008,140940972105,145237708874,110339657804,3644650234838908657026756776013,281815159004971260743622292214492958799,3644650234838908665822849798224,252573765135816230549585931148931764305,337644682622678749505226878858565652563,24989711405599679413259709092335701,147387617366,42269670743487100654289191162679387,129667010653,146314006622,139865002079,149533528160,310729357443093595971653730,129667797092,146311647333,334985983202574757716887362800646361190,281811264772426257750606996552715341928,3644632100508856551023087980649,16227651028448488187694398508830827,142011240556,3288099320137791868688260272237,3288099321908733349556975439982,30506011848043778176203174583111792,3268289863133344097525284802673,26854801702185222375792807223038067,217629079942496937877180532,47375869029320258097269,34388352219162156208247,1393956765137815488747451103605635253276794,6154882267793533346930356730734165266135311712500276596866,39674790119581311752153971198857359,19959772940111325255201796774367380,212692057483959033993285395959386706077,20771574467875786934626448950464705,265862476112590165051119559366939251001,5517633525045715813878866650675975493532539351144264634688,265862232723678548598829126245079847234,26123706422582021984586,281815159004983351034998308820271501649,329669314608361220000863099292069925210,2177964678688214697677821434983189379027291,28052081036439412785315818872928229280233286750429692065951250259905089985,90620818492581219775480730041648128624978777903570,522133102036839458212752655662984412036877509647056707758159215303779558826225077939448949067401609732639539151245823]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 16007207021949430165897791981759654387896720487022507613165086155518362748225283773875524669293848455334804834001027710042355463419974682693389700562475039191972417608923592587391650053013438674335862017136989215060049622745435020872495977674082544261118560648884222084289857540667049020991909516949585325847838007246725750021628221262962420970658465688527668332949150067752552415222168224341745777898071553942527212876844591446593737038595529668580910374134269478010014444603450188484591883528460913658783190701813728683259984972177045000449030506941094826838435838574851695384458074250189658104379113353796254050500377334510341006662645520468691244834279987322000572115378840675084419392404092813757624011733184795294947990013249593878205106785927877341763101967871528165682541317868610875649247545567410594514461077632576911283094980522811949705482127427233499783037527207221927710808504632032768766108040881780589037657616558032746093510652606418966012966549069187092115744258294731699444932280197963280012432696861573570171151296085894044713628531981497621705222343957274443974264722584185493536867376219506455222457787949285651316211251836228120029012532886610893889706983378067315593099845540153831230466255925584127993109146493447022589190858230882867284379352915249967344308597971540167473483141599682784529329872637888412610627176786283310092672085196870270496102414144503829400526887729618577937617705602114063633232329180655403817157219961740136743863132952437056374243478344753492615213452518575155703252191949190587578410516159884128691235781444200724653971990897411466988333814618088871480765437023447730262396592581616076158790520154770495506770186888115944071237673603950148175792902142950908872259902930119324978974737442897614583160857845905893472774774635917034069840038430788465843899346351606969244588562729402595660484806736558403729796078134616476000927484765914711158441434574079193139650626026175968027122412819757692478980824830784534599114838975018811042405626040089459977207554089765493408790612150550009505451244654713686630232723324026174869928354234108136105117815743157516363836028720868752287863058223131253937919159019408436041286094769001474168686790371183358946975768162915541123246849972025846070223244848028201571065013683233051392807189348182812782918225060417949074919351752104759022856176422706706698414611748142832344894351016886190692411880947928389666325953813647322383874525080539465161458013560294571898840194339758891600858468691608654742152048752173134260187130159655525738880655591151957356812714738378480935448745958359579526277210029388345189473820965223258858797064810365369647046950883861452748978766072323737689572547468873974834054573009290605391496653569133614697121168122558462737851072180750152494099673956397351830551847531612961917719133282964462164252987801334488101357623527095553196567926195477527138874464734586816393914212711916365156866132490999741488276171295504864251313523799047420712594528275242884864484366592856479189871018611939060775004003401090861529394880759418901573748052653210788060306652560605054259979960296606653498967271562785762301741111180121859700689546727196197262)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [34401264525765547754731697400451596,265862476172014914599720371987679810155,26936109646286007343011323707789932,43162096766047774152942870219264624,751328401830199965595201289394025873053751355124290162,43242750948432238402841872903017076,33207904783999414309495,40242836255903469238386607994999417,30830530399284353119650688324735612,41216362200273177273388948142854783,3723878398533908730527130325639,265862476172014914599720371986606068360,265862395022569459364472591800288678544,32454242362093741088905258800255635,25962752089563983969351706162401942,69453588572058931065890000928391208906539073494444008455788594042184201201776641010969389566219784857,2911758289621937579575088452250,8478221252782195863393690876761397222852397211179149574808856050792200710792232963920119462367900,38944762046103104066176506045403807,337644439194159096572332202881644892832,34887794776707811614253449079100068,4952060006904763897976056320679,122047429718497046194311240301905140033911867413177,42594189297145527381072347183256251,281815565128544398711162796566763541181,2994150061967574519789823667248536968906652305735696157817832202774281376896651969,4575714140242945341170752361154,4912455596463820795857493037763,44542568424457712653901311507501780,40242836246231324181125711494943446,1644360053834124851059899494347431228150487,41945152189828673927506035142103768,4660955911744665424254986754827226610749713185441651490810361641831428758357751560712305850819921329982542559,34400779250852148744550678072136418,33330795725536205076082528448241859933227232257104711072836268235493998088359518933734,30506011848043777671793419247850215,904031575804392245143645056591249485087655456158094059,24502874109260193320881697697501933,69453588523165589538891203162604683516610158633255906008771398859384076756263147631388682141181678342,5031294213457524220588436394759,265862475865002157194043504385235358479,25962752089563983933327306921513745,30506011848043778158188776342065941,206045106109543777467506061348937241367,10544838503802665154547823053070619421558557720623975764764,25962752096817538833002882751959839,42837340469862738669863241236419362,43486615319706200879726026239841061,33270087322654151366157049038319860802853642055299520633204448972449057079519741481770,33512920934182367500021981776672800666183942910181038073360925523666420115170392544043,45434994447018386152554990564086573,138791064366,138791326511,138792375088,138790015793,138790802226,138791850803,138791981876,138792112949,138793685814,41944676733798531495709248820712247,41944914447302065171209562179834680,139867362105,139867099962,145237447483,145238233917,145238627134,145238758207,145239282496,145239806785,32845128502479772808352662971535980206566630547341676192523315133059272017058216809282,32845128502479773131893416746202216042025615559256865112930615007818671767131102122819,146312434501,146312958790,33087962114007988942217595709888920069896931402223193632679791684276635052708867871559,140938810184,142014452553,42918707850803954107855503203832650,143085310795,143087342412,143087145805,143084983119,143086752592,143086949201,143087014738,143087276883,43242988661935772078342186262139732,144159773525,144160363350,147384931159,147384996696,147386045273,147385914202,147387487067,147385520989,147387093854,148457952095,148458738528,148459918177,148461032290,33573629337064421209947461186594799796557533111986228512992744786711361124010169996131,149531693924,149534315365,150606156646,150605435751,150606222184,34059296560120853477677326663300679523218134821749263393305697889146087195311472120682,34059296560120853801218080437966915358677119833664452313712997763905486945384357434219,43243404621879115461828206064210796,45515668438861625791706024665813869,43893095480028267547037878207058798,44542132587345121000604190248211311,44785739406633699313910045381366640,45110416416619516040888584421905265,44217990394058842542234905365320562,40242836246231619887554211526120307,26936753373896771997326899487871860,2994150061967574467133677832969943619947638463900479998370284502499725749741163381,37159692081219635016118158491751286,26936753365434291260024493385880439,37159692081219339868212979138925432,29857420399139886651724736125899641,4417277155666058993050818909050,3723878398533908730527935632251,3723878398533872701730916668284,3723878398533908756916214698877,5070913132336882697309108835198,3723869935610413541557664486271,3763492480381300689683561190272,3723878398533908756920510714753,3644650234838872628229737812866,3327698894432680633322242052995,4753961791930654664802058638212,4753999269073784576075503768453,4912455596463784758257938600838,3941850147122770305940413682567,3307908780684068547398021354376,4991683760158784831759117456265,4991683760158820860556136420234,4357848780225334956892925727627,4357848780225334956889704502156,3723878398533908756920509666189,216680227991626146631373964474400740238,3327718239459457803827758502799,5031297842006212819711761978256,4991675297235325671585865274257,4991683760158820886948710454162,4991683760158820886944415486867,4991683760158820886948711502740,4575694797429831507103957062549,215350837716757361801984392577199215510,3288099321908733349558586053527,3288099321908679299764377228184,4555885338949590164649665762201,4555904681762703998716461061018,4555904683533645479585176228763,4753999269073820613670764811164,4753999269073820613670763238301,4575714142308998702820921643934,4575714142308998702819847902111,4575714142308980677426222142368,4753999269073820613668615754657,4912455596463820795851050587042,4912437462133768681051288769443,4892646137688395506226247963556,280485769175771770241790212776003834789,3446574990340905884941785371558,4892646137836059539611007259559,3882421773158037992859834127272,4714380351523042100809141457833,4734189810298395324043813131178,4833217762395335503453114078123,4833217761362263787724288037804,3684259480983130226464554357677,3169281252668908119269104423854,3644650234838908665829293298607,3644650234838908665829292250032,4555904683533591429792578016177,4555904683533645479586786841522,4555904683533645479586788676531,4496476307207549781085215986612,4496476307207441694694159094709,4476666848432160529054062220214,3644649025913053013600563106743,29856974740725743464459209144701880,133601450509340172055972434709887325113,25962722369331634563314672255538106,29856964829951874714095794441851835,4555904684271605314527447880636,40242836246231324739633639013782461,3307929330356966659838521578430,41216391921713714539212265485669311,34401264525766285732600836907078592,40891843652658051479112226904380353,40891873368057206489992163032306626,40891873368057206489992155247580099,170160737931862242278741589795606893508,29856964829951874786206165306414021,8478221254274712178004017586516647202486656679245790415186776584801204705497400612904012830217158,116321486682986974174254270942079620039,1287202962678927056298359362745851655836206944544625608,175400714450346771851381695739424308123924785664969,265862475865004575045682733644121641931,8478221257258530127776689930124738204524459913278678072264539241628510685009145492745442078233549,30506011848043777960030392737829838,30506011848043777960030395153748943,30506011848044368562144912617509841,34888101768912445249870628528559058,2804120805930403098809978071122750625520494245975809389629107398513627,35374939035030261663501614721930205,99640556391156838397381847441154561105799385898710834199663583,20852803147537131644335962473632737,18823888675247665858921779918803939,3127684595162375178911149791905005946026143907669128779423561535722490,40640610187667662770918011662932406004841449962325665397963410673240904703]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3166825950430731319972897232621736612898921991571514257984600708402558276189022745303998639945985191472679472809999469479285800902530846292954998021629436785798866209197015740625651500569484002501516412139049575243451161849934304113806511629988491386908334335059235802021805759712244511100398848140686088986171651443671602645649932350731124539748491664192792222812267841867971016641222495107695691371024500316242593352414091342506907266818831905075424708838893464122536156532814241043275710749255319995626122946228570550650822702663999212669344555593585465626511447386985215010600953424535049447468885526504066651125146581301541484501518800246598564586400808093309707936077157847877394956925818879478305545910782498544418764563651449124357112392939110105796503373536410480294410979922840412551559756099236781119581131652221335097997967981453182270718936392265587628862012310660231808907549920562525329433156727717089298891586206139756267488902404003568786935183785178728323508881222402564185261660452781690783395714691277615377554952684441827105547769975389015988139733554982094476970629993319061262158367550879440775748437916733757893745842010800744890003187748444032219509998611266101490246864516129303931513346025827549469229722388575735955753583340680765180142062133663488924399780861136908701980304662873722805084121788026808951035404091381269697096982045785514230463805443275734858600196812790000059853544830212953754912943881663865382141189036799599810832580663376764500488278792063454767858054307337430666094621135004653569769308382727140381055676362910401429576820016667254531823189264885716398636952091540063591675375306136879272690286550911837076280092099412483536690302075402015632373652262040897523942464963768116807541767238863865319119023472020254893599949021580247302669190659627179254059412097697380844884824069999992045384398748121522001080866891100130235617323494726465056691417856037636557768824590541549617095746670337530712396670506508842816019678290643531609902503597288285578510506528016353176821687659029707390970629213945089548798625201521765622178514516047712060615243644528387814322431102185217215862128856895834335841238484822204235008630148257118039251415999068896034307545801368292575966431731131545087490927203396003837023419575370394522350836515518248758756721510927490919770410544851035825761028985322374989781222580839857417475303881613805745539436785224061823133619029445355348463535886412939125478764855999855351012865986669359933356634656945235845343541916781652169107678664688083151414989265548367586730782896154508747353579168101297796617534747060647436938823029379254629463320600828684058957063969132060724171105149698892650866056582092372072687195954034513467994022214422963509926962247430838864796072489258699885438107100026134780116256389948578243908682111432271551281723739074218146120416611751884198845123526522214309216727096096959226491514391740293816177096590021606477460936020107429673137685231673659283884287926890771557276324483930898295414589032247493987333210630542736064093827758851694489945231209374844908132015888607945129743346362571776551659351245807544157524015503354433481564203612398167819321577760239471109775888668124979075221848542558285135214338476478058926307234158789330391314734779548452292913326048277746597353489603930905685852466390114151975922588537179164697259921108995591097203825013879936906209737400597233043257860239394370926648057283027695490281784911548332996004906643468277669178867085842642489352004448397765903834262116135025420969012765655857809273200842867290610689773337069677145791703772190074172277827833181671179880796856909646792153932859202628936425228336300520620006618447368222379759094709118445121747244049504912235273770683519552233951030304075874957061214693986099846937454150445335636030655171472176123231915948084174997573393557526886282796807488620)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [38944454997077481061004461380473932,38944771949623418457329287430149197,12163153856342387330883731875086823016473211476660699272277,30506011845625926320801142173078616,353584789282056866021444330250694628442,269067292692314299619303703446733493123626950936662664505409636603529352155767357089256551,2204199261735438736146857927580488011558759720655650235690774269942834616215288393908508693608,1211817838284826833807451493486128418544266443065896922672701560917554076298700998331798929330819639546987,7602057936872654852432700430013319804888357645171176871023,265862395022569459069324686621476656241,265862395022569459364706811967606887538,30830530399283615249872336041448564,37484250257423127868046414793086069,265863855375867962913309200399693517942,37321812696675042628810070742701176,96427563187681249660379117067344543429179911622976408907060349,372203474579307724337596985681841820799,21987023397308821474045466914395264,5531221893601067047596593882825090231511880834,38944762012251852933385782236812420,253903155390880393487528392234463106182,38944762012252443301271329315493000,30506011840787713996916018015605897,2874788520043643710325391624171279861748874,33270087324466273981330192801375969583387650662663791162667511145264533123583120512139,25962752094399687247816819930993804,25962752094407951443202838046872720,273045878583592592756546761430501817407221382984763696669717494246173038845475548373193873,106066052055253374378616006709090222466923001871917217854330005,279013757420510032462411348408263667488426856794331869279003061968890952809625948879590551,253903155390880393487528392235268412569,38944762046103104012139907586725018,30830530399283615249887734573470884,8478221253777267332094145094838198451817005432288812095458361195237352181036657666533093093676199,8478221255269237004259180073560142030836201005036121338961352399827157807161028763597249895208104,8478221254274590664851997896101043315544659738962461024670128046562888270328250431279150915916970,372204367015233805325378681560091399344,38944762046106646003185838929745087,25962752096817538851017283140588738,212686865177187307444816908431369082051,279013757420510031689132671545697212293066027941014582253003647138427520086052194512016581,1229744545225148399539608684796559867109553675381133602926079690503340250645019692348677106117552665793737,40891873368057206742228918752416970,829430722539922471021843702687614047145053515356690814925503665358,26286993318060046824709804441834703,265862475865002155865607695309296112848,3288099320875715681430851163348,32453885830526723783090145503745238,37322139533397595678552304642299097,281816538684205374434173162794622653659,34238985495089327422093531833013468,37159860451945310204367207345001694,69453588515018442162208912068744373894290629562020378148691318399226512317465248594691733720037594336,275035171529231738551889613560522645572262378734635800513479935323282244109951927507752162,8478221255269237152494768075038496988906921994828373872908403340591696164430626468267997065123044,38944732330706457938591391767598310,101248867491562818833801255342198914292288746921722165474497767,32453905642403350847595833979311337,372203474559489802933572223882201470187,265862475855098635551324661907001447660,4991680133381362016668612302062,265862476172013705378482625205320029423,37322139518890485843187749662102769,281815159173344405303593612030386640114,303082807254484882779267842521732224244,40891873368057206490011954241606902,4575714142308980684023291909368,4991683760158820886940388955386,37321971167507623768772758745552123,3644784427818549221708359275773,10074067314484415689028474345853423859667786415663558300492356792989489188262488843794841763858345754431591679,676059216453744724770723469375464358000972656099637774227487580906612512400827536703831179527993183318660942976783617,2236791837356790525289385252637867548679847493520351537341558604817666992950878723868757333250,4555925234239507208155616023832,41216391921713714629284258033079577,25962752021863252519134941309998363,40242836246230734317731287641003302,40242836246231324307301269463536935,3049094187148236516265884678856758157972779,253903155380974455616898176337311634732,40242836260739172444787531461334318,40242806545342526317202417183528239,11330096293040006539402480719477573655202960697,751364210850661336409821458473685593432390263131084091,99062617404,446096283949101959950210367,32846217877172066114978244472973376579322278043060920907258910499870226656150392673600,138253991962742876746046859520825103682,8478221257258651596468165856280469019923637122891373389506987247302563229920438182275220326847811,2337505251030925999026462627142,568963797014870003817849794337960113435450285876554103353284399860552452628196010244805539077106107422023,3644641772358171363418626856266,285803329829580036330057194135986017612,303083537579696609788990885333387449677,40891873363220765341772897511544142,40242836260739172444772137492321615,1229735796222249267492275511888520484214046416809344380733593727699040710690026234091850636324388343387475,1229735796222249267491911083614579091495572847096831058404463745673066462366350483828161558912384750851413,25962752096817538851017280993006935,212686865177196978851373818865549481304,265862394982954168886535065768265520474,157129178440825475785569305188822543174088672089436,40242687689799242252957645939316062,30506011840789780536655439535543647,30506011845625926573000522282571104,34400957516636542958292661924271460,3723877189608053087101741962598,29856974738307892383735682780534120,30830530399283615249872344632399209,3723869935610413561348873786731,329669314529122173022133540928552867180,29856964829951874786206165037913453,244591987919657472651088141645614847342,265862475865004573717246933364547753328,281816538377193826839723596556755277171,3723878398533908730527935534461,3644650234838872628229469377919,30506011848043778176200975827375488,206045106139284562441307294615890335106,25962742186043669632272908510729603,252563705030939839788697532302248220036,353584951561122601090581810463697343878,25962682755250377395114879172908423,37321961263987309521768161523144073,30506011848044368562078928765490571,281815159173344405303521543444453660044,26936099727048771907200412662764942,29856974740725743986942745207379343,25962742176372263093370273354126738,206045106109574001941288112178397484435,25962752079892577412450068075025812,25962752096817538760938691644265878,4555904683533627465186666747288,3723877190198438993646545802649,37322020685109933053746711951349149,30830520495764333570149508827223454,25962742176372263003291684005385631,289791500574969112473224703885473125793,69453655358324429754242103618788792154396636368179331631541384288922808544549850317879726027972285858,281816538684202956582497904731738084771,212686864563100137711684613937781183908,34401432877147376757435356195067302,455767690506018993347859881,1043088755224959566147056975147616015550014378650902518013677261295858951195163251540901762478,3149774629902527456820021186438076680728309925539403898381227693495983967304160688,29857420400348812579478538015905202,30506011848043777960030392468411827,28315135193648142646317009315632564,40242836246231324739686423089124789,40242836255903469238423998906766774,303082807254490927555939795688977864119,30506011840789485172573072236778936,329669314608361220295884897078341965241,38944762012252443193167342312887738,26449272401929003310474641363015100,4912455596463820795849171539390,149835152877050174053617230312428717424248237652529828172908905629015229460519694453378889017465509311,30505942510102213065038216379012545,204715715923878001794837172006498735554,37484250253795317373500194782680515,181245115454917081531403911285460973971637613630917,253903155390880393487528392241174222278,40891873363218994328232227413595593,2308639755673024554432259088073268546246090,2308629781919647840565619933301245562066392,154929522061197964722051639129158319831460158379481,568963797248530267937629483851708230336615687314952482524210653435712199359278605462039652374937566975456,303082807343626238195071916825347626466,227315350190566762419493051415436924388,4912455596463658604682418623973,285803329681024812730722144474942051814,27748455833809861944499745350948328,40242836246231324739686415571916266,329669314529129429085700331937922979308,3644646608061341673967591003629,40242806535669791468595893700564465,30506011848043777960028201499235826,2874765256281948936106044741713923188004339,265862394982954168886372903193915430388,4912451970867007538901256017399,30994037522090575153807239197201913,34888101777375073651259213396514298,2341300877396022094652780702639967132095995,34887487749443295939819111531877884,265862475835275876673440246468148991486,29856905399157844589160423312856575]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2905222387692173433916061540705231638239930770900428723599295428386781780345294944863100257479737500255301393481940492200634683427866797952646054625417128592873833018035088156558919168882590072816054526712569124215758684885223569385367433692077207924282970705297757682474469168457399092923176789130870251532908319668492904148809630732055668624512866940580645160898522026154574485308119008918670549117366948308105164913011027009882782473551645770407252077664926028343445012880768781716112922027937234449495557550863766466243482779655498309800479801228140899850120836628977913269010509771614083614240718801241502520254233907495046467393345651608274537434125728931742770434500839057891483646534850683198548601325969874291421134486069407390822872406066591761789525170499245504314929863086291621119083473410057235867104025063252705636099390711486272349485009071175728535610312634244609265398386230112964647154082713115221498234605264497336890733889723398226831306891638929264840302123444060270151893005140777153455570109126179709202999497068203572607708303443222468799133253098079127245102059923869629843946350957238804835523569088752909186312933242612136231172734067144737670644317175748093067524873582127808524681033958949564981774796757089521071800756671686820543572113622527698354732249638075496825988240918699960775423122807522368683238121612303517637116243596621614361746082135159653705989220731784576434022826559258457739018549782561989435026072213355332790966485806228557289532082884552563927300554044064350521574992846043737847042845601891320609026755524502541046534240891981636020306150167495697526103032911594570390952451722753396206891895372612489213235777876602024766706603691259733679986115438342640238837111833681907008653930561887735108958406430318785286077595114708687455912443083520657698374405028366531019730002649880669628845835602285363368169196125352299472639660538695927991044669995765895484632838738709840251245546966353011823678623279502754148450267331143759723127407528556668325810914335251344763056865408695070210570616723296366411762243329472227846718602938614836342829875960106333546219299978518903850838153383075726617542410194195814721595978212155818640522324564950500625665569869274318151473120286288179803330828198571645520162516949001734590463584484762167737823153311014530514250472255032544257466834708286768649937127896637916143944043216443867681040618835319756097522584780894902188024117866242393551747973780329857827664110840158600195338700530404931318634007200099251931017134630923721354191462965040045011278900512217695026535963685773934374907085050639066890330918786031300355689663320787481487841196034777020940741333318181670514584735892185734972320097052186318561088546981863166535381606903275809192530558638735576689021152286697882020198237307576658234950655798865406378220852579401887357337958387179336953712380025394039772372758084089256992139788558243380339494288646541995670443977145294271205439537557748062617293841326778884012080777724695219912046918991026379401061755907341664554984257390948758307013265111018627631637899000224600165581695486940822710903560332848568754844848451382993976841357250334388820484628138875305990266766811458686246523358899111764115397721278751097030492279569791850991325685390276040641517412471877300749111739295685584847911795674205418206948575174753249549734722666271161466805000803886754530978731109047681714744883359798726020893831513582114981742919099820255801585199729945692918417243791682841687218064681781483373856298185815208857301597372152740369670911965643134105637568218129300847497209332575705117086971824246462035540231866527635547918271196309169831867080246825)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [25962742190879372694534449812772356,3723874771756197643273661879815,2308629781919687460694900454526919250286132,4753995645838190659735691204149,281815159173344404860799685675424421501,32300702005673331507309999621230496557669352534646670679212539186934333820710129309313,16415090826825700055800632573953440793757128335,2308641080357651632479820136886931633215124,40891873363221060687869446086891166,30506011848043777960030401059362465,133425567396,29856974723800339772459163562972837,136649414312,2814896166956965548166833973446692259829417,29856974740725743986883362989512364,303084186587093367470663023254363707054,1862167348761093205970323260641212109592239,4536115777825355249546074101427,54455112777958980425396,37159692092101738334143883918808758,32291636405231357677767748917237431,23853123972656866553195402505590456,36835133924361464179372770690438841,36835133924361464071286379633546938,3169277632975053047279622985405,3169277634155644652601455580862,3644646608061449813135206028991,3169280050826692261144004302528,30923207477201732332889728183732218470879884044903330974336952087341176514,3723877189607836879129082042052,32453915507237153225034192329905861,30994037522091017821621812698257094,5437272044353652465894066198215,5467009204911340248280034842313,5556111869978225804651614344906,5358043881839388128300522247883,4991680133381109799695511459534,1034939118317706493709492902377986940908647109727772436360013229200453705082739445672874350287,29856974740725743968868964479964881,4912447133983047440458673821394,3723877190198438927662693783252,29856905399157844589160423312758485,281816538684205374286563181407927277270,3723869935315211555790528485079,4575714142308980675212971579096,265862475855098636879760462186579236569,265863855375866753692341680591165986522,8478221254274712178004017254909296614515557920019894031267102327367825035124966206075984757135067,8478221255269358650825400784816354002895065889618693259023142429172631765876485999762632318916316,8478221255269358650807305620265426847448591828493365892669276177135542435611503284952544347428573,265862475855098635551324661907005347550,204715715923878000761675388690687989472,22124647882680307497095562130999490004940756705,1287211731421223773748432406832740116984855020166190818,1484759992229295328476936901707767183290829680346142435,147926982212503275611261168638443396983564253457672602769286774188001987234546739815575173715135567588,150108559209490457193591929801895640623112387366170188688881909669880604054615062860182499663429506789,18724296300861998631030404491708612811488315041128254444048096486132866510362842956465285880092391,46935299484469405148339414996370925884715087912516953595182650448501282539,55635704398676391728876,26773830569670458164952863059580654,126335341539640237869073282227444318242852528349994689434944724768839287915658069370476271,3169280052007283877461758482160,3169281252668782003083959244529,10073614885226209972666459678947853388117772603591674074347897491657312448507425937571073541376368634082367220,253322915653236591271032653281134333713448010176898491548198378929240100017911,1644360053833817841930156720039256246130424,37159692092102476203906832300873465,3644649025912530536666133599995,388070205934956382462777086,30506011840789337598651277476894469,1211817838284826833807451545370031537364964433771244686797489259457122220738907475947394439410835681449737,43242770778445114142980012639426326,40242836246231324613532849448195864,4753995644657599039016400852762,41948588736767976602444545603507996,303084186547469613035870263197219165982,1269252068551100783196012873192609561510283487569254176,1034939117892732841290306529267491322641573167292276737816696477570467161831129570991017563948,269067292692314299398447820348029209488504815434674212410945518402081964994070136784164654,1644360053834293267727412465343777556862769,42273107290426403329227701624084276,126335341539640234997582806475838067221336827823069455561248989321148826244884222578267959,15386816557236001726939582357227904126707529434569906237912872153577856699653584889455981737023293,2177945404801116451703865372547618703939390,1211811276532652481289383774610009823077586014263763180552477659730189495769901255830693135675637411354433,126335341539640240298986753661944522464524490029828988614120904914549247874589267663001416,126335463134304463168704421505735458240060584592255981750319901514572102219894437691529033,126335341539640240298905873821943070545140488984567929722099993481281626157145956832253770,126335341539640238973231346685127005373967566003312992286210261436296623290431461506160459,126335341643400808426636592286680660325273983781575641262924626858406673307225809991767884,126335463134313509646585889824135267200765909958095872207654666081935135753808038286858061,126335341539640238973608815558151919518899361336856925067445247958032164131054684201293646,1034939117892732837671803417052380525042114543309476247508489569056966645138384409728257627983,125775394896276962918906609439261635394751121555399509105578535700827785492063325794876595762371237712,1030352034990337547874207069043719992096125500768531627980624679177647565038962519415026888000317608695633,37159692092101738279995128829876050,4714380351523042100796253968211,126335341539640234997609771360424960613476237794163239694772658690985891337664859965232980,1030352034990337547874207069043720654663774792662655221717187457772091000345423847772136183602643093428053,126335341613756224330489313192692994866409118622578317845010241830492415276449925161293654,36672854840491326939714692990801751,1034939117892732830434356127953923714692293012045045616245356027267353124677957096224112252760,1034939118014164479297345338671365229863904055574123745059553462044705366709712602438792910681,138898899253135115585332945035246177360185226693274491571052711930344363624548693211408701595811583834,591099238700505477987999985153458986439940436825658206159108173384120187001678247995730152180700942543509879114962779,895967350459632627597082710869128754940706140152829781765445444687882007881086128745262531146563482818396,109371014460411336132876407314995731533923591852551865003034316195605016742254764314789645462249412445,1075147476746768491306204168121195060148340614255410494630019945911364223528948370986447815806964195661662,125775394896281438949488161274722789772095232387130682417607218724883719918930658993434483272729499487,895967350459632627597446953875727367953267032151816151004414793360925265440324745046803199193599162455904,72155669239112056245517235143291354333305384165376387054319856750323650110363757136222327817656743205104553301857,125775394904437042703372252419428903259454947466537706103804032611857650848026316274442147872784258914,125775394904437042703372247895748277719047818507701680463679361388635023956643417869218140851085514595,131243521716394573849903203635342435409603595590813070037327467063032966104369970767488490064992278372,1030352035057148253826025491826297047606628479179999399244366320223094765378632601238591582746576501086053,109371014460404373485972007889822890452554991176768976464659714772690171988698906605107136978007627622,109371014460404373486016473861783125970857792010704777757209660283102159340142776173421327293755168615,135618089919629541694127087330568266159847028077348766373221446138009825379822881468438258253681923944,1110982845708758875285018947223109279858521084252987459047651610695325792882109528959006656237686269417321,8478221258253298069278691668507782332212253935628858475413894517340002053653507474997959312545642,8478221254274712178004017254909285094577512281156826550022485792324504530649196145667953807333227,1030352034990333473802254400071548669912105717151436113560869108061625924153242912640461069931168630577004,1030352034990337547874207069042815366398958967991784979660244304897543893283762202508468625625255787370349,1034831524474701304439227306369684971970312008014074803485166453371314004330268058321245751824189365950318,1030352034990357918233970413909106357178550001679100978690201463211377149070347446126429745374401141413743,1075147476746768491306204168121191967990729370620794553066148940012049219805985675653037792519389847230320,1030352034990337547874207069043720544235833244013462983260516681787547626260639458417386002220570949195633,7339764534965310485278285506858361480327196993622067823407943415750891718811882097617075400066063502949226354,72302195819537835672667113226378521040920561828827333406502800360697666743748219439923834847012789048752747321203,1021393056021610034744166594383649063640902983180849035824680540863825075966009917800674094579343186990964,3416559603505303994113394542625258151047775260043265545966934411540004693695010685,8367251914929029404624212741279790503229732749452489887638335197438771210861336472082513370375256406898513790,40242766921589124758391021220960127,229281433779533180148281934331967495660543499035573688599191631209562167606152652191700872,38944732321035051453756143542736777,126048801236874839409104826186001320515283085653597038448010789278311286088713025412162337455829686172,15386828780944982902740217705919203968897993340191620506945486482869721396775831585313822765225950,1032591779732535722444527507839120133691314211260222056255716175120823076399208469837216211434045065140221,6155175615288617667869261363238063520350891119204442314750,12457503738168233989900693502437451023349231772164022867967]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 74018307272438261897533190801619110537850352458709252325714202239692102886142725953397485985845157091070769049587284969421677426891071884678099185087903046816673687559426201589053039855406885540147518763881602961469935978861257242785122231051275112229639314473663301750633223464905664823267190206893568022879898424040774397142211200275985525589438677725739180709942184987709011074776332983815927140189045572963567518894195752568090953643149661753706830497168689263544857475791795261514998577992597704689006119647617091391088259072459218954919976144719220981495594437203659559146175952691303711816355216027239965358444915762554373657553331811398529212523958036903284521473214671579298317437499573222462556807716801745489616604301300343026653960594211569708897631495047263917906362772021572556455447413933046976140057820320700610735387770704115839735858024378888341008101716103655967931152823986414331792904640696747609046748605930275707489913285480498874459841789881487215253823585142898682939639295857562457691510908545552261385170612582518758456973927021282665204588140853403606376923229876722637452706422242331230570791290774568902569417351719946570265887842277401638817093421896224865754651543094254482515506844755494871965457416080202934008811311519029847425984942335847762086140441975928135129665292101462200844622048866648538918422974650773020177248303710039786830116039443236284204903012880712036565778563072407932240348653089610151769782008748756751175276533657651849047782092407414633185448074097035768785405903794349684870506947562709514593675011541939570531131641865813024020115172887022403886919096615647911126032308477185628985623356050475556861645564758352834676537446307397673892070769754216256455362115679473055650482518737374365282702511142718156559764920779486728197378358931423626584977908125637878710841546378278209396518386917319224830959388501585906971817356706204108870919927135045964376533568214252250241260822632975938805234393494694513763368321553033806973274673449049866585885669543048331828489225301926289301045455452279144693212707401284370033533987011155964687986015462042187227895486354424417941576717483724146775748992288152940047397466365308516992752159616730359320558019083800631746444787811797594956522600722219280954619499269837496730639937178892828623519620836332454023696782511335381947971902954088368294161694255875994293509471941431293581346070399154435260241554573107882080509494161009914511676815328890783237194425253017640179865270296674115366045875755425130384446944896719626033688209586772257276481215548258021219783708155741044413613269957727780296432428709608479895221110417716711047539439972374189683789284197380875643711612492829494929283882221337260605226118614421319635831461127854610873426903796749280415793813518304913680597889595493817391166656740426035063241227089864314520479517706438883500440525892500331799386132952797786377875783375485459674886068858241326169389696468336284131955418707747995189745866795868216744052718545450930884878188486991220273163329501127362627046166825817134120160757536359017580646859112661646177476938445343805223859876007026906352541794911743941048712777420102530868371182314492192188374219156940664882893289543367461550282107568298052963037026166533288195311585486360746869220853848282753770587483449034809221691896969714942992748636670336816564002057376512744615706850603766453671967576117041397391245384095618603672053956325669045717809542429665184763481086905152926732860039917710364611657006336561017065049169642671802)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [265862475835275876673331959958191183921,34059296560120853801218080438040472150386890806745519872492930077178532826096289191991,11182440457154461119136981285411326733108397118503178573902,102286268495,303082807343622610384487175481714808912,24989711416489013764852949767592018,281815159004974887521045105129060309076,30506001937268728167679700815878229,36997413005813602061590875504646230,303082807175255510453650030200640247895,30506011848043778176238361639622745,40242806535669791468595893162776667,7847281165733071547641704979449485011740911404200826968156,229281433779537703277212606118671552267484734316584004762853346150999487444873389923637354,36997412991305459100454209546623084,30506011840789780320482649636116797,2177945402286117476354167615424755751459134,303082807224774321836418643356385810751,30830530399284353119635293014464832,269067292692314299398447820349033717414650015774885136914535183766369361673526342261938497,1287202231928277182200142455520274339261030427176409412,1110983392621605205558289099412017997080005570235499359007012941890113448052882680300645061060603100535117,4912451969686127687807693789519,36997412993723310739679069849524561,2814896166957044781165346664106196923914578,29856974723800044570458016686971219,30506011848043777960028193713592665,29856905399157844156814854253353322,124681769533887943694356271014595357560426060290243959759374257095874771825803610642235372730965301611,62276058618860788551177695876029087650725899903909604121221485,40242806535669791468611287131789678,29856905399157844138796057965861231,25962752021863252519119547878775153,27988456271915671404816277437208886296626847892474024318867329675244448845756780517752,160784627706615053042306989768226414787526609475962,32454083870705731396463146419362172,40891873363221060705883835736955261,83493362046,7339764534965310485275301567439902760474264700133186898367340678846107632507239313755716443083988302696028559,1211811276532652481289383715324460464909438496676781932561884258327218325962437420652045916387484998572437,265863855375867962913309200400767261102,229285440556377188086317293794094675084330155885941028272247955250581917715836219886672305,15386816557235698170088404812747433103148882906580583249299267115533852348956769388932772244494840,4991683760158784831759117425146,1878330200553189594561935214417794319207903475012886793935332264148109815431028455072665704959]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 28174238095155309821846616192849043989025781594471171612089326669372219416336126693262301256662162759562303444723167045773099109398796017137416193942852420044423741281668884878396946444521009627857374315504194887716674032589074117586382712991099696368384415791062807566199653222996717932916828647985598756101945201004846257123380333289696121050819959658154170800471011256725743850651717530365489183126540840871025594902129653230259208364274540651562865271938912278841206347854170212627501451300432299950426085397927883874199311211718509519456503280199265970753522248881809811385714954774153847730994047867865581243022907279400974751179125058398448632185265519635585163035132518896780195367609076126685952177688754598974473042306093990168403371201083371733038191208897767380998004067919931098077081207224731916497328942999845013937041624212116170968176405875766011034343871879732072837425143770252452010896034008967212686040989841371469897053543378862303517981932621989984521939999706127964329315113687500796776618371527456012488400485987221874137864478719146250078623261847543213179945999385280774595106933584784190867926532356688529557935825520307378821831333919640479868448380598573116558506146490951385532452335892001088575410469406363960352486907297037546507849808221883814969899188909696425843061514258819590081950175965835066619922913857985071625557790028889137940249056496294750162550567200786988438057402100159001045030325525942441273794534208977315859384029871772127939276780380352689129262609846152163124240230559794603070476619231082079359379572478739793950682361480219148891592231285330210119932503440247080914641282336229082838489531349162014965807656595879653259583862411917577417347156049545410846979860522836438700268875745681961266136255405170455342531097202749227275526257206979399493182816077535757067644015937611828961117649706664430359116409979817043535505922617539881594191861150994840294210826778151711387189002888840370974178170433174323562126828634004749911705735119024904575626649717065765638231558499839853167736897814893751274866409639499467878183323613079257399620374264018681371277804359856572988566752067036744412784812983511274040150565417758684848046626304135576736447824721218638944062860547969779534631401864026457791950092196656849606471632172811095092927431761484139996271463540571880593538446880307893481787482556634124147231592532572162038760632999400010519079147622641954049647806980056367951005646057698177631758216756570567241410118512394734942678465504534467722096477544138699705287294413887031093848388573290188035398802924711351199989815060172087623888650492966414294033319046517408851594799826100504806024140443293321607709823023807243511235114620309284416010396438316395306907176456338572836496776202850693794241260291307174306402649504653325399439954891366755910336322649929794776300539029900211686367510824268982097459713464626057571250979462882951468282147972177464808284022915533779471494486294400382392643955542944506251544639919152476201510981094965)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [38944762012251852897356972601285125,138253991913213185178547718289151760919,11062487347334487942603347811156493484757686808,8478229413857234100827754871653897556131636344776277743619089933449015362443712568236391386323481,8478221253777267487731379998406886943879279039794011096725832255488038099210209524588083545643546,69453588547611017783619982235624160168572040592841926629692734303304296088484539823241095378335439387,69453588547611017783619982236286727817863934716435663192471328746739602549812896932536697703820171804,8478221258253298069283215459561264287990110770967323125408856311422464966543408082475593903905309,8478229413857051953374360165674751647705190177991009322222743285353394062200689090140193958664735,8478229413857051953369836485049211240576231341965369197551520062726502679302283866133172259920416,69453655358316969602042764812679670671550452060613190371333779750504635758566363387935841637227829793,69453588543536945830951010064301976148788423497327506874121618281663410368877765257423026229357320738,69453588567981377546964847621989242593072951162192636206476768032888327473411251226098469461868157476,69453588547611017783619982236176299876315285524197206521695344203365517765423542182355315631675939365,72151889094240310346082186468669715139388642339108789318277652877921656772235523323791892145140435350340137130534,38944762012252443301271327436413479,1034939117892732841290306259668024651135175220622125867620389741199022936425404759954915072555,8478221253777267487731379998150767450541347961744674453399145764088485227196074086017599248276013,5199501717026612215342449859120,29938936276056856999527197572897332,30052541969905287592446690255143407613727155728119414551131134668818996857148614908471,40891873368057206688117553503115833,24989711411647997950219589423766076,25151990495518135063633940775213630,30506011848044368562083334866082368,2308629782568823608051042648757317378775619,2308629783948037376709519607059730924837444,1034939117892732847623459378064114635861664307944456638373442614540424168492571918033222113862,3723877190198438932060203424330,1229689317044145825330815818750881007138296267710427443612309388513549125883321719240700205547998545451597,18824324472458768444223765541558864,281815158995071367797147947480680503889,1034939117892732841290306205734967280375325982950855940120669589884872204419191158840905701971,153389435296664975201745351889232924705719029020631643105358543169056782485709316404833267005262404183,72151925796942049122553237874192747585910377840012940479643382174170532131439140429133566893366704969414301194841,1383049780193289959319143387364022482639451,3733735970368301969457898134109,343626045096456277037905152906234894944,38944762012251705233330202360158817,30506011848043777617684252483951204,131243588470063516995412555004188165856388334260402125536707118758911306190824203046634141993893632613,38944454997077333360948881503820392,72155595394727085790169468145927551008464853896473499170569752468452082776960038098790117573512990412689705015916,30506001937268728167673103746112109,1034939117892732841290306205744840307719253219203785755216013692914768619612992638020997356143,2047280961558776777804144056641924014840432,11330145295695090796410666288185233365271648881,18824324433768419273541641257097844,1034939117892732836764085494878026446073360786442505066562218701078057802903184407742810430070,281815159173334733749390673818695244408,2548182590276177104085420999468133758147193,1034831524474701304439227254494829324936481104201335316461265124403582591776526032822802764080270029625978,1211817838284826842261946564336404454006462652267198968505243823012033417226795083131105888623903065512571,1110983392621605209537421366316246859925743975512421123583098916831125343775404268408048330549713307179644,69453588510943374105776405146781641505753237245326770802846662346251791119375680308466192534833994367,4697654129345181984426389422467790784707052046109730473200140750804080787829725457333806883918733834380122753,3723878398533656491556548156034,4753999269073784573876480514691,38944762041267400769710189517478532,23853123972660556010098743354432137,23853213104343384557478536091376266,7538454632042734230404010680856951630183016440225545192892468351232415365940439447798451332490027570622967162430390562442888880512679479905676743297964517628578,4061289956599886960608984158822377693807746220456171747820613101669577745741912739,30506001937269171051664865461279397,3179183572912907672899575454378,47371563053654512605867,350926495292236060458169623517155629741,8403947892784703666673666245490229112391261670281866283533589276238358753574036801830347086299980870801955508,253903155390880393044518271103933061813,8807603649199256634043235592205381608922816329585332968405443774951364996001431826266515552923938826748435128,3016268536164266604342102009509224348615480805237666945722,30506011848043778176200983613020859,1034939117892732836766515152236555853828581511494825025934229660074738888012519582830483217087,170161630466852544761167127295084993216,250569781907624042811965614090527251137,170160332283670170573570653771986639554,253903155390880393487114028083395926723,3307948677597569298569443351237,19554471406312863212715522233998024,2582562669543299844971312229952625444567220791461115179528361303603800252697047856733413292611625579055693314901890570963,5199499298584370930953417956052,29857747258833801269723975709629143,4842031312869344856440752021099654901685429324726216418537448512414848229054713822649162841239250305096878724779675753179,245263174269982397153456799217038072545,312791155337428347239074753737939911011486511024257380438693786859412774165978246347302902592185547356752771128236774,591068275459996464105312588417787988329217547294609834238938525076543081093982190104697020586955828976396413048462067,281815158995067740428888890052562918134,16815458853089688723569809985718076696085142267,11539956782058940227862371082020421805768960888254823548198480353525962514095078232461394282890083788004018114331345083578149988072954624,8478225339785099284391329028259773420118509074798824102468940501687309996986241674178503538907905,20122190606767415188096556566321923,212691084086761644380191205749670025988,135573838597,27745622660387233997189075466124243076630312594829809949237307557494648268394544503558,1132574708316795968929658889488231364565770,50623649158974801655411017821867839179282077787405655390821141,5278692396346439946563261831958,117294962608751839419677506006768442099928513944359,249920907941003381356293728587022637864,147921308492865038437643832946418527408248168430552056380878221216808889021897760684152195398312139561,37930559327922571189036,69453588510943374834484743677919619396232597512320616661547298554963672802514587455340198703353305908,17201147286443001844329123433716534,154872262983045312566622359407538510651,34388352111407866846012,3114405128405215587671587239875708555851561073518678973250,265105403642622790848270313263656510467315732415890386875641979982186605278171359714220874,34401432907372293261343948778249036,304683694895006758133308237,310727142806984033635146575,47375868976515513850705,666208714904646104967086337794011962764596047889923280297494558190280287999981258534890739311788466650710271232318292,227315350279702071877889293716518902613,18256159460035093949570041095134038,25151990502771690035364911351896919,223677990558875150698683224,4697654129618955468167419775628071581355391294055532808008234932600440603074287091449521182903647883907046234,69453588510943375016609952324081719793286646719704308117117970533544402414889265002728895577992993630,1034939118256998090825561148987318277579458647789267008313817462054544080529480151119031704532,4660951429520817277267164949976667010055386260060165302597917912320470821996924756914469066778148783704775642,38182514092714936693120338278959146896071617352615986442165540395465729844632012007589525766629108510467530693624,4660951427333366295547412949054717611441853102250577092304308070939751957845489236905939275639934744439299071]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3256527621389730379913377534220963958441495778489552389516436500658711486049041813985396825009954555929151530964599811868430110606567897307686274479843676796935893086517779564478544881365958575530694453933021458684838821230296734411385799552256400288036974598510260445188197262070127766919210302529955814344260760383822063991013719677328006762896567122598176285469400032701686985621920564017577963344615228947476919733985905396275946925325476132288017124938559093746535051348868341119513634448489916108682313754683025521952867189537294800081676953903472735887428881119992355339475762103360664801012849947181180747957844551694243325708198221463884568193081587980916540526012548130381762444762808574080782747828272493638281212191076229746788486667220055162112151336893659472181857161886790184055134540677065536195595356035672341860393020263060092909843609262254706014939314261061888271546151567553929130912623735369307212965628420818760626659673913071661072005270435239598490976260961204087530711499134145658232176903449478769238997560948285323086102847099361058447702104896345948706094174279976423474356850139934429933546659479240792346919930089746776980522698297688848928664011571492828655749599649881414032355317874359897446006663267491846824655967564982235583807777616651348407947874037267199263174228090318235896233070541240121124890646196629543399035589886256945803618685826666365204485779594989966666373130640982353914932913783328955022058562702292628397436687328583702160821069956144988964419963667815938662436795161092098849315836676452941683966981643677689851699770027333275086590737708520609835030747990339131873050712386610912556353676600381718865360193585002049895027632011153094710545272937453521812373369215824466528177027600227185495137424358500223034689374405583686554614072198665587333896807950502477559380640970223054453264469199391133213702653375599599671919790610301064035360799085494608588044285754020717383257840551616509861847173865190282425864396553189038046749975938303555154140946832580689931511234978278041476584461165299251597874473776401115300907379464313912244829203046426755430917940078863463518359163579081729380676403705991840036115280924796859332005304626135102690794741769798807404634250595583322041076585800759250610818074140287083064493026346698772505171276777122446968846657850346868156515689844217690348017604403573751487092777916499180901746301098210481941280840286492904294602633899692113254867902004961212819150053137510710608148758484250439868846097009396457126574613040864013154726229923151311712226203235379926179136429659773406777343712508072823423020991697129322708386319419573669250730557752144830232103956948546220636780013133263368187983589149016864004408342391453510472857400292619906560219614062294685476326918969008045355206332662558834744823130399644143620750790146769641218281706198257767914014649308002619679571522435520158675345119486779663567958386291687618518478527413125615223080982975681137823120580513200756265921985242183008446970285247818656448022691923109624873280836694797072442987062021529653614687556808986445143036257704616382160999054601655105665649926722288127121031651916195023242503987494554709783422220835309354944499894519707777564065251982833922224498981328587446590634610270299872640163317216482731674599224627002158627360634243070265539227176080680547024929877236451352412839536272946559804189096072996833)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [116927892587787329545843521772612853030165166890079,3564773477729068701218099425060728984179385688756535486554891759418228094062304596,13631047040878708231298012071337380,69453588596499881215506813459679230827905578946851142178126015624514065963202439753263818559371877808,1034939118256998090826776233813226441744712025270215530459963644654572751041929204560053149116,69453588510943374834529233171694012877510025036984032119721218856307336645319354445114951291342691786,146525977127231042538583808618966706179886974868949,171958756240019701049833283042261244099525534636469212957979762696456914734887357631513611782961857360638853079231075880259821055]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12375219520347928964210496543321386679473894189074530056389400466383728641396809089516474262579799900559887620986393635884156171232043565851699923715577526268711062031708926030083472395015434570258559333278542042302903040904449784837774705510697367462041371514276547781681273356257899519175511063041649017634485788146048444878553843543159351891681001739635065168521563697926573453520209451099638946115055529728605659579155163483767471198784481956913219852588841227039500713123462114486179618258347410297706798714520404863870278296590154388293368169138887736703050049458539234319078675520622200578955796850243857808871628850199245289652527163311681760563347945099872036057467063821004599839723860499764404485399047292490563322714942122329301135159173697561371786639400858689310260802423525468703100733935574883431814120026603359846520506305373346276013932657160176600086458739198347653693970159022540848554789783516687264460322350109178512747532809893192401797011067162289236173802250914212683505085893384498304328792667560039841540900067854196291126996037021768326800369045595506752968888853099604904886572032683098707260488560662075020628424546405244825451262673533357900529378560054267854744507532584592204780849939756237706572618372943652550272351161820050736775593609513269816186225027214723897358840029476344671440337454865206386860022028318814793202747071268396326471104516933470570418972587437822713533369605533599031386487875815691271216785702391480005594463708053737233995325678922438378781967968503088807083182000454817471541406758068441162330315095689151494419653823890648699306581925568953237550537380841982033800215841088220712598798975562906637357308668273453949382632922340898748063827593120169859466243086169647751362700139952190517411334907211834866251699767709184567034504169096048713337755551322491654932748273559817190450932663967669770416555868772935316495673616070762811393088987321914947024900650654072018468025522446039267613341798032115020313042606764963295562535278002067419504828378997854199425041929434582284209700206934381553258928249422268673072003138009657958589679243439033427178702878316935435214997709616221316839801624413718026784520205322448205477316396659777178525806857508050910839306030083149073096397588596186171074576018860032851542869876122826620869823038395233581141958998732867681357565610378797229034211512991747833454440803110976216256192260219349167006605820423092299953860734235809929798461734940515020268591675212402473353260667233217282981898229366756190300563285678356943573913821427294313711266072232932092497856229906333164241055447945780741275733891247051760596993697334445152724551060640404392805655704759736200193553603110473664072051725297313584351346278751867275763418131558448314278253219966247937981839917756842937381365826034753876027792604)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [126335341584106212258979632444741000642173779443991322350045522058615951036449650918301193,69453588510943374773776340796417766089184002893954712907440607071323258456640116010422771160680242906,44541984052677983956524303715147484,69453588510943374895193146560525833021650372070424644572591045401117720004909222447091726802588540638,126335341539640238642324990912204857722031079947559703349792017293853609483253521458929507,84326733843337401075597382791937455773908619221138950166387438943129798650521400158695919555210359449583381651303,16020937708524718350793094501886353154922094607265238041492956925683723913299020938082996468588424,131243521708234492729778573121783339731972435617797673485935181351766405429874452737728168220449841055,2379024476075711897699703171257147155012104874907380469739974133151498978969788324,171958756179495755253171489867079510044105187595804031300125556236874803123829653590197048207894112243300060183486073832453808053,1222600706832397805577397397253104198393942411636900083808900207585750484678538543098796656321006866584566668832245056556718438725604894671642623]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 51071719493973457883153468946328043837706980734555921002451713427197001591928960299843343377978649973140471309422999006985298996059313327221552300377195977628311650658831481707222447464309688820487279493616346924924643954644811170914157296978927477837879427620327930499251383946949373801261002389602671578706587758460616319034260236142565094455160620796683794012979093553809560591082889449153764171061738571491505849617367560882190651560336527482633816800424461772232421869047106778167270661192135436759363173185758774458086278454674180159402029797586526553173054724918933792367407354430158250029605360992108294166567286939257350036035609664168897481701644224803519230429196367329204495903235891124754762378778490223576825957695071177738371111736141492606776924156674497691700799631545871628040494563856318041647597781185962582383320338500553013387796162839805126231149885198289291256395303091963254168691911632116339672898442272100364673388809693163208975676338729005588714182163203436463573093891833014844298165784556165512903884357964879045085094812485227053085272578592339345003098875554618821005332610402823046875386274144556643463182105374387472481763803348505111630108077535984174965843863950817642939412973869373541154023065968434693209800545786201945436495390497755390408128193506534843195183200458169635469951822205339078334713199724094900175997340479213204445146195175099532167938721377891223538224092851621310261160288269329180647485289321397841018674970569907166971885071216725056121230532811704682929990054105275894627582509762023301051616708977766314447477832107643116913395792850347522780508280032501012577465354033234043446652576737757931315861993621890160507241169998145506131221284697727577805320820496453179569454956097285759107998822964384352486076859619281244864610188961187100067155034018525806950956263697277375411916993401459289823245773959015126484738377202520257688081932830386713540220930281028593002590170254761229187396106980375771294499421407940731224082556205714721249173533533366511974949374381205658442095889701670796473358166223350662284013415085765061953413631079603177412960965911023660333998923741285986938757314082284400210119818893645720674696178114751836907045641103755701312775356030305682697989709588478424803470961875943476426733015337326116231546427731474832436223739480182180211082721217139291011245697189241941640936083092121652240462807553906362586580712800704303532747863713614461623383924782879419078742770224406534049499536875132258911516537405358194747364985897231171016615294286526114294739032680406091788461396983414757155316690859669815172021513191952828810172665550603182172324469821947658650971832587082406425837252399362971308736898282356561237333555435293108425706885414532013588987988941805171160587241861338970237774457235736)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [126335341539640238089807814295934497291343577687536378394370528231330567445191609551003709,253322915653236591271032653281134333713448010176997532797003559288484502183999,353584464723875827563219733036420636737,9927283403061051112285381626428881649294705857657234543868253609543084963054745698720947163437020972503801925,138253748573827632040485981406441775175,3169281252668854067275066941513,36997581370494353021875997641023563,3723877189608053087095567917132,3723877190198438932068794376270,4753999269073694484289868013647,4753961791635416667837070057552,281815159173333524528423154010167713874,3723878398533656487157964775507,2177945402204968030898932367644568360329300,150108559209490457315186598548556492657689274874291824450719887259441852986910252519997997239727824981,2285680700788818192264453673304274024839882207168976361672105767074668414996492507481234743382,1229689317044145826326008726482847755615324557539605044292201393585075938231962184212100840116051578986583,147926982212503276643304023966846233335468304805400205574515706552928511019518753782220685754063396953,6155175615288617667869261363238063520350891119204442316892,53119264211193750301880956248971140690111281551581619948608272153025454173,2060145019191591904061881327710,2060145019929749903983484870751,81324306018633557735240032464188508660807216495797122230591083009086220163154756413209109397462640365980977995873,160784092488722312939297649208754659926335821193315,350926333013140101358080030046031257700,2535573241235889011043306938470,2534650852709798145226510912431571927087699971099152869768763695176001850462806119,30506011840787713996916020431528040,40242806535669791468540917581389929,25151990502776707549752960349839468,136925250427841938644420574668698067054,3763488853012987520906568310907,18824324424095979590810715439767678,15253317367490944846789895378015606319292841921402539213921478889886012484980460113155991269810306,66690969631197032296141588486259545276733544048763995127128199,1959754944575352308698437031714489283023626205651377103449322040517846136977439781807796527246,1257866775377427699580484558993,150108559209490457193703102874200769142527993945141860559123657518029070727026079682835652123252236434,37159741609703309695206124794847379,1069699889406013868998261842070,4753995642296361760984998617240,211377797268785384159713270826738150448106612052814342345465565006257106652793952797204634,30587131580520512534162464670556315,8478221255269358650807305620265426847448591828495192948121901394028282173938144819914006310953116,3683344577108080485331836113709625401821134153054151424131296325442331138813599901,1034940113996222162275265922436268648730893381872794509673618287403273663340094660630746243231,109371014460404373485786740546049265661134848575333281672744871214890681359512245489701136595115581603,3831672420585703273945420019742591548696688969573855614466540440085778290398535848,3288099321908715335158465962155,12947516120026046677077149256520357755266402762425876422828,150113431942147816769260566404725755307302055870014279173254858534245736162004577338764172851814080692,12359313232959697640099936883613318500259034929358932549815,30830500683885788242436133570355384,38944732330706457938608985564258492,2177945404801116462586411520497713007829182,4061289956378882797805016789105594837631864683725155492246715231151837074980085953,30830530399282434243902862874026179,4753999269073784576075235336388,25513157709174282682218376104739414928141933905928956340707530,4575714142751846661379248824524,200728275761249002707384825279825780942,69453588502791748512921117472895521659600864975165295819492713702651914288812648583360007174527393999,1034939117771130750992438136957535085311211143727443891486743967759039184619394446356988305617,26936753373896624423361110571655379,26936753373896624423361109497651413,7339764534965243707161926463164628079504749160924652824456337398116500744958353657539282167872036179636920538,1383003664255448561511985237838963123902946215083483361,2341300876746955265890076960502016124559587,29856964820279729855037263354241253,34400779244806634040559831465861351,265863855068857623359001335084450586857,281811183622982011441178835392545431786,40891873363218994328232226607898859,4912455596463658589289255051501,175401428183101427229613827673078337083423846736112,116933601937926906882782451130246118097861403418871,25963197755239946611986586878255412,36186334530543126292360011998667061,561542323011098906573408285321560532610044795396712424587273940686935704379187017772166924892645204437660461286564152,244591987919674398055284643813293203773,26936109645077081469346885291647294,37682752606189445923611180067440684938073250939489806684299995565758885838001970060594103886916423668825069090822954903150915,1229735796222249267491911083614578097603652405830398925263741478932707811443072222088786556107658101268806,265862394982954168886102676221156925767,126335402425901581114023886932854106171241415034281102471117086731793952542675671894303050,329669314529122172874451501947819565387,227315350220309965244987583531793981772,37970849813664483375029306637558093,5486522377953713192277177360387315661870833998,33207904660844987031888,26936258217225494326579274665304402,362782956644776580333276927962603232970856751746977755976974618795672443822420,285804384990262908855224656473099805015,10397712945570617615941737457233477653778472576532402676056,18724296300861998631036738969746646012876071252287870755814465110653540971385546524498481098793305,40891873368057206435948964282638683,3268310416200443119517873316189,121319355060043456867103957465123348651404796469598,43242859928264339102089824987947359,20528185539330978968689959257514339,303083537579707492335030861186820481380,2482865657495113662605295542835860522410342,84776730046938696971980846140639459486599932551531,289791501119667565757524826864502841708,2308629783947948232936842063320129469686125,1256606171376208565500532620221379039977763463489819247708092861220726312194009427761946478304439516537201,40891873368057206363858379526676850,204715716399240931513455381263373738356,181244044981035926398163225265158865411997170147703,40891843652660117640569063149838712,63734712477577798532096439441792910493701390187058517859380124078412386844824954487842976851578600040820462068090,354246563187936337726579473214343553406,34401432941222511394496344577286529,29856945022911245697644836249051527,3644641772357612848886253527433,993848156205877428237341806108847068824440280237318540,29856974740725743986936139547648397,29856964834788758746355192672199054,187093619676818545839800549486688065811837476676011,149835152868890094086655786096764526946459503942215069984212417769345111852102257214448431627879162293,1034939117892732848528636918349357633905790886128026450609609372965728558657353089526746161590,1034939118742739422631006964012487969384644475505113623552044769591136944910807246609485767095,126335341539640234997582806475636954754543832492554301902192620430590851537591238880502212,348932166708926524136348511668171514310,66695873811493498059393455224436731883965214737074949441298890,30506011840789042432707510090342859,212686865177187307444816906229660819921,620620080775840645785335672151859591705800735693434747760067765925837066741338076417900059231441468029595205730050517,1034939117892732805101744382283185668194551410256695754919508268633496068604909247799224279548,1366723537740868378508559498185853217808894,3049098175319011596558681878287285693030911]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6658332207947826236853624621254859079874518015797158378399919634588500423202876443719847241128935441884931859536690795578819226362793266447804226704252177002091455408402891733499174817091245596317983288068959943240649675312562655689686961786578018232609544299488062462456541055398323258071998851461709377404586130407214207729435168233088134620902602333712153371619171526253306370026392939108424730319838038385404478805116421291564115422715477427610256292093660831907613094554676423272198457334433748871284451363342248804466511569075799462355763425945841394610606522081648892168712077393911436587940657714005608182097085273926319607335753311625813722231111184705704820376535970936764383824456177633889144964563449737522067028656694611380594065752995753074522215559825556297184303773260879863615432145054133604662570802004726860198007885244697562814130566693756914313332518614828779998332801794652490752456456763566256944307303593682182231934494176158476661318440957559398528096043400621768353016420933522726956972908310562889906514792737816487601516419257533771213245460269905524409560769597882479103309604356586980294456196238892420990882539862335090264979542453937175840928761952265704499839656125155465227048848860971186010650198173502857112253873135716387395895109679114740212082850454497069226707962234534342755101429666847681614951723196377412973467826561220415210961752883048366096958815260813692453677826584813994562603164776608967595952105789502468173237609313206886712831543600391696263800921900066245150879961313234362294312350594100279690007456791925029675605663193512354796654610001131324844687836391409798762853284863100260861836541442365600422553966144340147853423133977984181214667620951871670913099413550368814293786487178432299568511348924581567154348403896315115038639213777267835628274508519149112792539874950970230821732450936029282600203294317081441721052094526810886882948605783745606591256049861434800935312754406638945239580554583631492857582656627173906950454836345513852115199576001898570557229878008873225551235708104634689605508260893712287154365985180289228958244860904925728141115211580353577605339141814081631831235259784740780571333643728604268533654067647177887546015120726385241946457947686711818780852071299102413864869320964018382627571685223939752820487357543628259596496622257835060235663554463120874014610109750805136144901122491553127403108160703521618709446478669164083359301247209397694687857046907142371635275155200869387518171509690299005748899951025456059303291957690416417323067274861158029746914444398996475843832520623118312452379906716113345417198432166799957949875908335230628831441160862215762524302037950227334257366227240748565112393079709570940809493508362394584890259924155546665754884492827479405561124199014075754963286088914404434588526582047441535486655007361875438336640854006168575777891857304597332005537056035797984620768175136278411953968766098755975597604757224819350823362596916329777575007024113671062020202140006320476446465418411752413945245168952260874739178595377545243739151723565702244520833310823557606030278155758802768630712017095900370437662543641961869501903396530897046551473225457312446590549605355905066219091246931824945817621980904933849012131317502247424914394543349073520614722378019369948931512320214897183121378461509938401064079436561335128312919109786167546063563516102498696079503628858320740298075995666299667061735914023181721)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [40891843652659822492663888360481321,38944762046103104120243892710253098,15421794621538114623728369931108026703435526307516419254201016753569390033575365157419,1383005125801671045934714585829428514612259402977550892,281811183622982011441178769421579330093,1034939118499831702350685057844428106698680049848627023793088097062814461091861945898024149550,2471961998055001573062166509892607064252975,265862475855098635551324653110103122480,8478221264719592908694559502367266145778783112161377980314639636429480043095822654909006900994609,1034939117892732848524219558042950936743655997949172547616570273878158406244651843643517280818,44285028887301828653964468745256548110973862067203525158000241146562355763,109371014460404373486023882744807289229361719350864477386675039905042261201573922855162498053436449332,109371014460404373486023882745801208108104750683813724801127318918358725651414034407480594516966220341,109371014460404373486016473861783125970857791667413802519265342927124061555375619596636890542446322230,109371014460404373485972007889822890452554990833478001226715397416712074203931750028322700226698781239,4912451969686253841373817512504,3763492480380742175149576856121,895967350459632627597507669689303133174969771440611148864404548970195696664036220947575581168622731633210,895967350459632627597507669689303133174969771842443739643767534742621153959064491365877928918140690997820,895967350459632627595564978553235584296011743819049913591847914177567552917968675553331528966066149630525,895967350459632627597507662278610415905612007765184608477848175968887984717649423058269070856254048543294,109371014460404373486016473861783125970857791790025419872521664676841163333383067791858717615447974463,895967350459632627597447146555574545872394219552315640362484057107992122917318123242678474242418010071616,895967350459632627597447146555574545993722207680274210924279420721468769168096641920271738190527314633281,109371014460404373485786740545497085497015552836889086912768173094708339812452859780758324038919627330,239227898507733436120414676722960117493732156497514815182968162851012764428965996449505859,1861977217711296978367907150620215446660935918058208877818427314004274030411159183418498490948,4753995645838190659735422771781,109371014460404373485786740546049265661133040647421872955428564755160671676461773875647127796305732166,4991680133380983646120796529223,895967350459632627597507899420809173929180235238561906270683459465816579949524575867401119062343551132232,30830500683885788242436133569864265,895967350459632627597447146555574545804989413960360010869204641169952235669966410195425651625879685669450,29856964820279729855037263085740619,25962742176372263093370275501613644,25962742176372263093368073793348173,10293790752360522592233521236009944272017473559140864104879975764486246808256917454275567688348445200976290382,2003795266946496588842850656000175609651791,74559916190845350768380721569481315513357168167143328670317524126862366113782667032091297371120486559169667768913,8478221252782195863393691097765566608837996212788732399807751380992785041612220815041322864353874,14274121330313343125339654678985121838117855827,676050796157963219809157681445395413945938690191324336662129397548201777783346912018676899650375801848104474277683797,8141586158629577356271494410717296921401622534675721462359,1508705228632775590832511816707015457364425294203855448,75759250501384472933852410629914633093349017020235592870010931267108061903628353340021547506409735745337754657371,33055360824656954160609627301463933847487504223725738860296667618706419101789882165216583001005974379369507105582155837842012,4599945386497735098097067879326255485604644890074439198152336641570975296853514557579924717082997274187148021937266500189,126335341539640238973608815558151919518899361336856922408421150842846223666878600332812894,669741501215052879916647627000404743660127,109371014460404373485779329853331928898564576856885739968033718138324750297259546613032917358717543008,1263271719916741504847717972698755879936609,18323798731627253075389639868274139245931533317143194331862198632439673415043203607659627875410530,8367632672356052794656280954503424951583787590784373984367705159099171201034268425981135514834653147071783523,4991683760158784831758849024614,303082807254484882779267769953964794471,4287333563724891031048452367559396238781877541017942055044491493426907540533224086866955052058429889307495793324225307278,3238214515426997990217296152866758920232135228273702015586817726465921935023973074275556358067812149937057830041817293457,30830530399283614961624373072929426,1075146929833946595020740559418473338910906232521437046977581914025131566411287392165965356243120967230099,1616421186612158891806447443278563904914629642245546648,26045159289359771937200821799133863,10293940816079268530204327648075024806689744507421129054788026465651791218612935120053996930372690658570904236,29856964820279730287382827313308334,2236825158195947890296128932862261094212915452654538432090404730922015364710050315562377552576,4600125158602274946789951464061926559573126236661191029704849979640100374970383506518560565926694592252737919449991062210,7780443272788782220382857426580166790669312198025761881141681010286024411044302845483779900061180314626663107,568963797548903444864310983952744448953426047378734329794485880010596610586443771593032475854165036344004,5649066897872284212467113313820127606811612574479210577018771207212700849327808221814452527172817437773645058419856614091,1023651119088809696355483967643032049798717234438813100629940296196366679121552277183164562652973253108505,719027515827586094963044748460379837161062513857864435002004723403388263326958540089242390317707512882117,206045106594894862638533492085254562776,1780225902381873767945495439852192972901327657462006895353219555457264532311912679483172725191123771986045762315414794783564366980095]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 8216413292188771523095578889915643967195692617717717703331730877630771149701683938346076164640498489369371538747213884295707210903184706212109299283765190294098057340526722220458657106444212534794584670008211034089873634628955869071182833288320818430967123681294923838567017372263741262789609058146893190715724338520094067994396013210989740367277949441861159099448012599833595383945559841967282203254902009120900194127219658170006098331579516547022077898513335947538760505406849941083373476075673956602624894623137956082721880436993992554337541487422743046163019359993386253691549085579343423036474428587991477771553476669013559235054497302040500221518691334791094585115443198727206581131137039401347911982783607716571499737185006301091609362694772114841593551418388427719307703498405243856061483631184068817751220152022990668080571411100444409076500302738407614152227384114996145672188378866823629158436726502319588926626573008158865444615626030282543929635508664962000902025772950776458511245458874437577715834201647577294597899887372478052718191463117142842138695728578097600406953461874097144795125777420424351362525508433090630341206141892047559857865019861771474445979428264621843838790533762134417876269531397422753753194269537773540086618422845309805151361578206042161416047038903865148143797504232619493921122037372796458374617181422949465560639473004359362243594649896380929705302039466979206507330344333509892481240157970444825265504578376661221552680414047674532941108228229275826424907780906143195982189500955750255912628150547664341110926860668593189412655640790637711700988579630603553772640743491139010785994261178738789641125029020749503415107074515889695293768186678764116946173612446518088724786134181623380550477951392339704779259343740252910904145270861839354978222659466325329116724642023960915057430529863363386361061633771125520329241262639806819583868635320197823242335733431902471756300995159520277806193040280111820262310131571824623857199842262034064997999035424899663628012910352011586768263416185793323900904344862020271003588795159708341827147091782958695772010793685129549108632872439567221502720983034151263564979369147235244184292553755615795336022217030242652330343306452546796004435766097489984504200849849250651775354081623642513275805261411550435015148239426426449136220872646531838302879684890065883494941188342694879260947573947559400162861238228232073101297716798746455664248832673368080529142506482774942990628706855843461367194561048569848312822089218858742421634104926089334612250987788847660457350571366354845966809204808846058135353020685730525419758278289132021880386155242923053558886681824606165614042883651742493768390807144555463494933464850098917011841177071451120400007853777324264782684926901716084396396978133759924433816951704512040160237510475430072484340508133222905395783637399984142634717956816992525776465151054381667520362003449140793084339754307845587965792744195833646041142630797473070429403006307733053966207257486007812739749605652514690801082298478221503547884802807901667574983707362015918037274110466338801300613891860)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1256648002546320040603586244326472664486387361788943448528275428709729419566606743339757983193791512192084,666200294608864600006087925490949047026881962752522441993931108240073522882754737665356451130344684332049587249456214,1047162827177569240103929191898048958867985469665724207418881938054779391372791919334528230488,153391671420324870207565653043910590537244165279772252098508207636731995907462180936613750819013534814,199442039594950504747552676833840280529129533469405226043906362547645543069063849475318881,26936159180811654735048595537798242,159656180682163050246501430025060278927903276823518526778496207934560195362684873373492324,135618023157807479528903316880071547622178593021413827467230685891289656495077439461373327283794846821,8478225339785099284365997520928283342887376240936551838622717500934232786947235671030124213544253,303082807254484882779267789745174095166,895967350459632627597447146555574545804989414964622728745112000718477342725889821930988823262260394829142,159656180682163050246501430025060278927903276466706603602006237669988703000311089277805916,159656180682163050246501430025060278927904007663540173024077802343119426594788147363685866,37159860451947081091712515110774251,395289857840209717790114899351974088344185463032188660191772414114882093190269566984214748368205956768057220992706047]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 336800540595218631928697534222704520584497398470198795893036404491633201852660352439431777517364801502931325496048167797186123990046640804240269015878814743207327122894580851701236690630985430629676781255943690220835532956679214871846334796741131996560883414468473478466157084205828494192215484060205482297337984101081153621023357059385452117239412576395501181808642524033836408271461659844872819903601269685554560735881605867911327077132347834172614870448104251390477488309479881755707761660343111807619910560491883003779298946066842621761638851608579046477973600251349020872245924925241995065624205076531311769910346016694144334637883345546430068331011054984530416147786169320209916161107016069807110216605775566337585773446683496005305236304604775482655869355757892436905225037028727709480497221446519120221678606697683411208709735401789732897700122681590872629183967682523775157876762178610745722467196040857189622159714045788941430780193573840653961084415653711657469964753632455038218760864493639283739764246089912406404946081880216781470555557847061388703823788813209327498861551375531491763585263113795536625582130235596241662567728008116209123509888377110222542795240527917461157207082688882598283157887227688054990725881914968584109749656076667160539593674884661897608686044692459406252651382587458254861389724264637253516089293718532091538830213130481795180879374973903449841560244324126228420783345935773258520096795793919755771584800101942978872798554404685409283681669261613696942566351739335947090081434035778677142146573481302340074860564628778730547115150397238256898209739048156687224759566545758944955855658169377857078088538079141595769358716826277097997022906517106724355832905644197362971230441921902566527732316239265266127465162525009803692179171502643491461287925745401402493483862026170557761074887598945717770912677712053012315341539608833257695702266027597981765699162173452353329144504339191182710461657275328630363966876359418319387464182539572160712897367679044215360830866738923933667395599932062568512004584001554664446929693226148437881804913832582292898486551318292805598424104595074326745659106225629263750398696998407791031438627652353914613227532623319508580256636746549970719438517052337603795990295123469771784482414876510751811126389267529680308716289129679342446371427958644162183439890095824964369098269719636860193479178362760543329534693180417063725489121670536659096535435032153889137016245643819424883386889909189213179478047203218280002041041942983730893659243005403733572952873793785629768293076456598983263379637306400382467798211291931243003076448497174382692497832181063735918362416004619844577931661586506053148688165018690330111142857077389404544391466969528301440499900209677824246668990377473804647302782544999952990837662997254759707385325797543700)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [37484250257422094832352882158151252,19489279868428106719543631594855991080066317851823575611171669525050022824724490462805,281815159004974888111431009471082800727,126335341576693704658046071993461760936806388713582713193973932997129092646278764979299928,1365044731868317484069351657248773435774829307583800923,63885019202873956660026973316201855726529984424385132930954106769597458366849320655143990025751195154252589803103,29856905399157844589162622336018016,281811183622982011441178789212788631137,30506001937268728167677502061061730,239227898507727101863151603989121178709172646161105810347391494932829552848204791804339815,1034940113996207332748310874238520903234187952323199537525030537839375766009236993209925117636,24130642357928786941123494534480147518530692858,1034939117892732819577080914890752009353878038954563650260458238761836310876713875145878513584,12316335193099389926613897222984450936326755201276462852554992390585271484263063995569557433591729,1075146929833856964442953266234539214454162545360573518937928893422084059073458783764899882645565049251762,5120268714971372010766963156915,12316335193099389926613897222984450936326755201276462852554992390585271484263063995569557433591732,63887698015983229109079151016592828000911609850718407937331344360132827209019818028487490421853089792745059493814,7339764534965310485278285446149958598273163527387677909028165987212726997076493986500488877762558880246769607,895967350459632627597507854956646906799761192587426262577796114918811136105720009450378359153476457572296,8478221253777267391360694662852542974284402817555048508353227748450362398547000323676403857991660,69453588510943374470086112511371653845653451752491986399922508740813229767282327408009886959556208636,11329332551462857711752905365026618076073206194014868252671]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 454001764760334609000338653486442299075287589101258180167730282313111194001148971857887861477410297235550116675473618156753093707718286228773903699570444722301429388521380407667656275595874148854911421545850025088731134151748785934906290593402822698867274701376067615729023816827404146002237553506162728729992599881082124855656577480805521296688569939115753980440518719213527989438855793618129567005200032072542303681211284913505503996029353019911057128676771572540039015160041963849918769692832757831754730820365266419754097522685968180284715547821974361082768212721646363977553339433165260715182407872845976775134775419987921229685839959706414300179604367167007162348351462735364952483084440161976306771046438517679637499552809593287930789936843758263791392631202931500574861851140669440650253143082092606858792060989821857892960631172256600568180129670541289302171299179146158008387305907667627503674094952677167555846803236625306690491022061219087907503736598963229420642505539784378805573437252894738985765513202883781833298546463810784955847983704998476298751644882264775122924169089556021408734122748608275996753471170392741678894178711960982683142964443737752215050917050256994702747900404153426931745448721614948818412082422316131952215790587417319942755440475605301784861027842408272470356912880520860412601465661986535903145737331354548374215828448099402934164993604408678656657821189204403388629493586599481582557328940847547876328767367624491492968908968987374029650096725365527525825029687287322706074850017335737582120230525644475330167784625940559490274947462433939360492294516828924547198256046429866645589372250471817724200117484391464476573158384342083222456073191050115491303120097132240120505349022416152362942906318133647657155759846244937079770116695297450681667175932564676883847999755508987022605789387931853295607549327416473412587617433681403492974243880977595478942632011408039135184178069056592920593904292332370456854623904132306148374284990579864470316598456565636547946014264791954838521920340979386493765549144582622559082636809185505629767782347134980987134076816366532619766409849971945311073617937876336569888365186525242939318802611336430610044751907438078256532701875345617435799401437130127429280856072525609333536900529938780592515932071080967330478152380532195949330743087197189647697550513771423726482394327118094185426485396821740656020419830756869080950184130198202188400322029411365403399693385958265044584376715505834266013927713775792228045576910801289910776553233846975087475481861015018979283389814408240706647798101339306666881380585429841676349392336353054408546655111938638733779440990561107299577815654318187491989753661892187378786938344114756277112732962061740613138048693582667498527766269425303277037412693832222459293679611667191663947086620061635597265720671603044)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [895967350459632627597507669689303133174969770637019515117556154855682207988109309013996331971105379166275,32534718329481388133791710879951040,69453588510943372405807717485253373737685884169108568884440756223849975955030899040304985558810208450,109371014460404373485786740546049265661133643371800087430038214740662401390445167896991623416620624068,38182514085995975939713776090361655258007893253325716167350032330824221534138473426093749113361088528320540289221,38944762041267400769707977877268678,895967350459632627597446961288231766166481541838837706176446908762951592102153279898295660885230336714951,1047162827177628525653618697790105827212309917874545081651030746023567593655803970856903878856,8478221264719593027267472991602811465625871411766683413649229803136534661265640038179228849645769,8478221262730178546249648825678804686822323281827888226697808007947545897247575985341048073332938,1034939117892732848529299485998649528029384622690805045053044679427056915766648691852230895819,1034939117892732848524219585007838335876714285040048458162995274126384130937469225194632620236,1034939118499831702355985841683223996025606586777852386044040938098822422983623994881899342029,9321351819491236721272348259284824632120079461588639580346396481739329202937068103568278505785275647600470222,4714342874379803979978128140495,1034939117892732819577743482540043903477471775517342244703893545223164667986009477471363246288,69453588510943372405807717485253387224241637364849560585307002921239756483507731588366742272029599954,126335341539640240077510762171616868072553632469290034866516279285879073345409742977214675,8478221264719592923517761034967500366106268843982317977119323542722589281911644767089064692263124,1034939118864082119644555492467969036854651874584224966520183695052676559523660135180129118421,9247955383469784257010539413031944808499657719023990903823137726379353241356341990608038335617784948054927575,1137859782614925121370965467956758823654845613676862487879815670002668611109540645909705651258459282319576,69453588510943372405807717485253387224241637904368808722399411358456091068577572389780709519634049241,8478221253777267139380824888336593474240392458282113046111835402301175820316940788156855700531418,138898899244981997111905223568430736044482002444020005838759942596002176117243911923336721430481053916,312791155337428334113868204803170608070362681147909372115134661012068634609909705232676559311482208243184061865109725,8807608129509460633406829777720483239799277218475212662198078109962831597594376042642082397351528192335259870,8478221253777267139380824888336595120146684248638862376119772542316886521364243575846838126880991,10275442763433102691001985179124619077970490484509320286493050357502010404443087608377327173459744391822420192,568963797081648106748376821639195637659091495915351291001732665295416812782245951122890757081160791206113,1128900803646213898560856861939662198056936869220304781705710018396415730003784685167275842346161266600162,568963797081648106748376821639195637659091495915351291001732665295416812782245951122890757081160791206115,69453588510943372405807717485253387224241637364849560585173176671312475806704397686304072939688012004,126335341539640236543816632614848208905958630983453003211548485534641157102197340391975141,8478221253777267139380824888336593474240392482227355872141344161122196126603506483612842457147622,8478221253777267139380824888336595120146684248638862376125217060106491898365050887869957413120231,1034939117892732805100198350627025570536939558770265792834896042809704817083829444925311789288,126335341658213149370484528642801173611827373638193149942949078824453865189865236855892201,8478221253777267139380824888336593473838412706016786541167716121061061564898704759139148270512362,8478221253777267139380824888336595120146684248638862376097992476991952782328778245260614540830955,69453588510943372405807717485253387224241637708209379491565637493240618615692519295198992903155329260,8478221253777267139380824888336595120146684248638862376097992476910823143914171563564825535686893,1034939117892732805100198350627025570536915613527439763322813908411020997015829383920838879470,1110982845708791469352306451372337699914404052179530267472273118857169980628169759558541765778317275932911,1110982845708758872300775971906877846483476824029705591482802791355786002765057932089069517108459392313584,126335341598927599680978636585932829287379164817318917794141110036251582177813714480244977,1075146929833914002445119207634760663899725953033633685240620639084395685877695503719261306230389283596530,135618023157807479225346459371362460545776400871829104535228292145151094991915314779147185615223761140,4660951425692861294565726876073475828840802703496906822436737128201460271853226841451516594037555513817934069,9761699073450826001522402107227321215667839716664121318094452650501294300643685283763037666779883356085659894,8478221253777267309843063839781964433957799003100941203781442720122526235494655951630999515932919,38182514079275919691634302344137037117057249562939865300059701199667646712317205148456723103816656505079282641144,1075146929833946595020740559417568713213739699744690398657201539745027894656087075259407093868059145906425,1128900803646213896074119085199366573624811014182570523568599883465703548748616665976041390042653044877562,41650803200400475261606667940091980740882109480160407872219167122350272549306053095935553588998978149974406105042968601798907,100622011561272325788274483272298919399719632233808764504341173695824785031354403871858076320656369916,1034939117892732805100198350627025570536939562425224164522475104125484547650092446618228992253,676472365726256704821988847279868959796227059710653467425311204909277729346685617973047378853635494619391,9247955383469784314050033488063106164735674966757659581299690929853465949681605935540183703546351176065853696,8478221253777267139380824888336593473838412706016786541167716121710098672215558212705460311664897,9247955383469784305901889582725177198519599927274649671313176009145347524035318030619522364718581177456371970,8478221253777267139380824888336593473838412706016786541167715456284754869546617311586304854698243,8807608129509460633406830142030192417947589325968028941993736501531716351454412570662894213974298974650214660,38182514079275921126995064275374055557182641413691852048380142059694172049025518922225256568232107598259205286149,898207642114713797596945991318893814036910235208172478129993410970130554895722197892924825261272338016536,493811707721131936293803078208540182032281903826045834182443026518460197130961191672091093912421230557526676323019037,27720446607413781971129574095362377451282591620808258857814378750044285322,13384336860697177031522712319561280141713701576101095847559196728085906600837440794755397561985420,109644487562831275577833791159521133602063385117361857660353915668398181483236140829735982987953154487,7358117004203735438068791457504887162714646911778989863631377748011092416056285683258593268073476653794306558,22124647979050554532240756728637273494009424383]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 85389026141983926696087036321042195477472019657372690233154877240251603938998601124410438492110296694028226335342374737130226956958146413311759224627583091515508616944255116297302039467630561725512870308048284985783661355192424379318814605658298759178539496678497732218904430400231058668377687122806790450520122844703982994468106454977493926779620866992963813048688928319912541099216770122838243405334126801895689345950669189912662214243556777763302206468330039171723396589999973910233451875600956678812752322859391624010549020252588980321437880461491305082518551968794645523573335437601039774766577029510066747437830233766098093800880929733936419766920856012513674928294396744718344985215682114932854403904438819863327110049923805821353186321624046776962079917308847832859837001593355803134146857585262054210016667051595885743846140800861614353175756585019371007372882196438485683908672352438060811486704652871317366681607254968319133392742494651922505327927271305781942362179434652042582100322820103102295686914011122523334393436179090740243441499425601279403786738425497460730090124553320909037299090910725398443331312599065186267511229073069174052287797283158558798707957486819450490585491425870972295963603768237265307822884971404328909432694100764853820884411087176177318329308885888241582193770971041095628487149595533864869094967184425466249579286267368113536045280429160890725470474234544909314790738809910527695277877464556228841106485632101613614364753875093510463438924817913596626341894667328058594790129864202021130431564407381048310247757049704737392328382725200029308937805631815389665856695042882003372085463948547746515214311171390326249260563324616788996685905739406431269367774672743545091237473554331156618966113723825184183545885032518643305027004968580927574822761458759286236546494372458050166816574715931015641078329808548245193369862042728139438993383653416926100261066650938596465492889402324792151017671201801451493156157647615086645320760573615015879747795109680026278134204501949514184293717279775649313772865026153768406570533784327101951101203515318734969508744835848413222274666395136687294028217374753124556959521299341694212842805772875674471160655588160941703247684327603535192149502310042394237214064882262065910790124140080532309596383461188637185249100606907000829134853906797795246246920533037641122583383958017955586718027876529513658725658243147120582643454685496479996441525100112982873695693820290090416612710489200917827749160338358676679928171155127314792686868370096407437072527617047717901234450037665425403521046165487975433568284040383173825492434232136197520732591895897075471051703693111012015186971020963048819044405669845961233740415079027389102088258683134650835895355428501798662859231939225872983660566252986545517517968625743630154881011617563100493466277181154298442710019484480398850687521290851135870375212888033634436213798629055484027839438883968708407621278689529053699000815301310783715709262376031810072454705115291783497294741587934115145708765508282272502274910175309790319777028753637745623388)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [33137992820757388646168547203268508182657953141163661154298908517404280260895437242039664460913986178228633047490484473276958,1110983392621605205557985542559934170860723535239153569465640917971469390924339062682798162866374971599743,13384336860697177031522717620277719066716841448277060139287919481967753614648425781440764952292224,13384336860697177068577995869325000862409132343522326586624150875354108959992708719124640402877419,109644487562831275577833791156429097318807878239311497700023634226438737389414962571878209928470572013,13787105077867413671366907307538313785752864485305600424864736874605109991242206502757619345737941648288111259194228015804841684328713215755509935103]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9288804508294365633195402555796618709550794130821253593448296322452576183248216205273893260818280212410008554522113106295427286623190141593964611267201379716618241755837601596649412694886387176667766721093301529660094598779366310882997053565838475481500252050391602772873150410777289010565491486014108686553092356806740969202815980984048527534917934639531642202208457794486408758797197454931274654358688354686903344341411352107524428200678244622786919386465377372665626242239318272254627836902193900671353729163386657055474582035926761784760345480888636214766489587633315972855646229541078440985583092553021443206950648083499854111611130906671015726426505652537545128249661202508946363331526002481296006111141146102100732051683207904832796340638112665564032696529670513467517869446050610959817188669227759904242054229478818086299530615641787668286341537385626424383345078663474580222646739521378841324511475835092173350618130954100858391191701013290815453696113798042201153348612119293750128747429099632211710280009353052263505395117480229490375784376215827602315169344324739531061338875529953249033908493324475914856466249651559125363834665884161870960383014830871872323015857273807393079913966698343420736503941455259212717689960855730824066110964890785998618737626296519742282106052786045724055673390646099798728265206961885936250409417479194944268661249636652655375359632533085651090369216784070553651333262673761483269083651402786782249763310020529812063381077905734777626464733082064255568214006643715350758148042711292163796135228048667008444049631852061430283765041589456146280638725536545155521645222810692435657126795349531302288085483825183616430534413943482007013715613344818386475006107840291110995531340736655593055649919819809821461815669101925199319031577146471760857708437318540667070043340173120156916182000408475408172323583821594537055723846195095695417168171486267767585924822409666965197475751812680438463087570075785935918195785229607724518464353201519357412106221169743047216090856936604423276906728911076445737892086744089287780665866735601253221779130258942168261416220932354947226794196019753634636089341432781908830578066308851243866992667829060490050654064321357266533760941455648009871482625535414822487396260406095392800189070158670715698828331606971607225552994433702340358745281186125922422017225205971535961667459389530754226629549022459984010522189581110408918608730771603213235264709926120691614215224118725054658019708051936389858359186374358868338353282339309012318676678545880653841631830519049781231095539645399366092685054054109258151524822432326550710272023690325879249963171499684855513350060414707444597803446614529395211636908806094104583560762385399274586311117982698676204975905197082577069)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4660951427059959954945060549454589975524660584623000119782517724187409800996094430769604493397567618752294043,131243588470063516995412561338224842605992406150057513492499383238617822134045737608496870830561668253,8478221253777267346898343634860879350273488910053158501104460097832160593970750405034322958593185,2562385146929157330283021994874847061641164172285731787413988588792440987729612913170938015675336225223775700646208056685,126335341539640238641947522039179600286124046669709303626200716035792319845631364037717367,312791155355780816750305292622334273173640369092710753594858903019936594504379029146374587487068806400584925749292411,69453588510943374530757461925421926311572546751334904408908584678948191971842795224583859979885325692,8478221253777267398771388926220961703247806203855565386509584544611241605126693986839202283761021,69453588510943374530757461925421926311572948583925683771894357104405487000113213526931609497844690302,69453588510943374530750051232704656953808871324794517852535583371236245585044905918073547611202235775,8478221253777267398771389920139840446279139153102979838788597861075691445238246304935665813532032,9101552229472875715038391214909652064062830950875558144141215315148111252168478352947386222040121037950135681,8478221253777267391362505902057703199320245364798051233134356343513373414271630683058764295286146,69453588510943374470234328196834623736020658455826402488416722475374445253745090327476933775163764099,8478221253777267391362505902057703199320122753180697976812606626411595406823435461231691293633924,69453588510943374470234328196834745064008786414396964283780335952020696032263767920740881884468325765,69453588510943374530987193431462680522036344702092310687819080299831477460197715050121753700704824710,82523053139767097156553814277522720432467841187907003428553558315644786361385372717764048655065039867875350916487,2562385144524213013861899825381856067270075511677896064227854986129539974314873957122479020210136989946504330987922632072,8478221253777267154218497450860630906105312225118146745187817827100337290750451857258507564854665,568963797081648124155965128093056420344410530509771194779381594214187617233903487990783201682796042104202,69453588510943374470234328196834556331216070762914785116360332960594253825443778637825953617548520843,69453588510943374530942729269195551102993693566448617800474533294387633655631298027361844833611263372,69453588510943374470049060854054917823342944977892216451268377434843630088901745944663576587490405773,568963797081648123658581183280387724155562049178313067881701174573793593342600676429507810156683271974286,8478221253777267161629190168197393475171827139465608749684420164751430476371735815964565467934096,7798464258163324787600948101921273681203833409941110317777452224619110477686063236491669498003095413739072913,2562385144975169901412458685893339441866763306576544577774594106624175535455782640733232198298831919283593858065297943954,27436385089939841069495949735930520768813290439782380650555009350244687704106928662986398140736420713335310522844115487534485,281815889340080464324028177186423057820,69453588510943372405807717485253373737685884169093595800032469425018683471254760865730276906340822525,30173958775669616609600672082385345066599555466610342978056637778613996393353137204734,32846988589318029691574983761449594406036949408078855410853157129549383325941276093951]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1778859472768103375848473325057940189996911369251151634434955300786788983217143009882675342014110590898936442799884612488114904174350195019177769351398850969170605101027266136774591762926216893820942331432436444845521075731072078808331793026680609622791953580803167807115882262868993553303576990416350552532292444589881131937478549276508357275012121188757993951184981949956387537170759087891846703143497112336400625037353172126574427904356840486353944032441739462433636932293841111404182356384942522372897290495821631286750625969758078080698321409748082398752519269557861777025076848666200089052111217994815074825086854811187847559405437116187234519306076339150751703125484831965702872782703105874845768924875295440248720282815686639930284211381609170251301199087301402902202617657151394332123714719240471888246066074956665085749639996267668776175712406824265066892511599332497004457961107473379256586918690664477972933195810214654764757398547101491646111375560016299031863974293139424936427529973610937071549595638581138247633596183758725826151950176737140363948729762328883550703680370073870369159252790493647386687171751640910454205845511882412251959391195015606210638504943745850157722594268776620107063163321180149713528826874697545945232798836148377438650057000534400544038805963457449227967580769415979030306468339400400424066152895181722534978827965811406625938008701112958424619534651246497802308903539762074631202828939331681080495144432516766150093009306349900952117157850316022997039043070741829485147971737838149174496012992025469805164684955717537894210706607368207730393511326098706388685019542607441846186960320005081542019541036362438809980097057640572656877186707626841718303864111222401399988758908355302068428020855601799600711719215441724485921997432492797831050467332298950622795880250438566549606796276393351537356413815763335953788098181930086066635405798256689295027186185404176282443719868322372722370184773009056265199335568534705443923810987931500244325229591208695020675574940968398028021253156900346841015852791967164325047407429920303104935891754441712385425544485179808246742996599869802367801454645013205777000292341522372643271964612446911917285882313618079012225845744072984777670779619684059830061005144757569675241082177046957071800101783275691680118415761357906176720373618560613322399159416043806457008051189085818720707993306691485269367907552471780436878751986821517940094717627713161509847152166908617807235151928666730374942261599358607503689429500410858052573397724800863987169719465981010514135951830947725458340477282192795439107809253269724137775753601854548203709313761200392526309819172270353727119032085698148615380684074022183556258642153069088182902791547909344208184951546474288771554542690846615218777767919845104595859734515045168570869533606705823404644016095541822962115811820174555355294350584362418617944011438317306592921831775095268314077)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1034939119228436288462283984711419547181880383430126566386029303255635518455637761501201280517,138078680223183891609491283650402965404740353961148932330049987105742514104394116012653676244723314186,7798464258163324787600948101906448674505645711780450046967468180274592213905999023184517765449867917879520779,1731606915225956565090126943226637687900472807097479583587500378405002878061871470441375313445,7798464258163324787600948891137921841617429739304825797220641498076684817299423602270309979647637066422005286,573444107586085864751475633498211642238781938198168703227641102345745276739135146516167134914780409736743,568963797548948265127499595526898331866774236557529308710345871108534268878397736080874148088753483263528,573444107586085863756586327067109368758092128937498742972284279913130252079323616641552915041922375069225,949721224271956966653902350971082982061073855818645150462800460801279849370634525552603299142313701387818,70000501414317122040561861597851265557374012042032542237151115879260765628781633517014825771510902316,573444107586085864751475633498210869243191097655024510534984527318894602214930263432872956712067344215597,8478221260739914251321290069935893879896156449933476830514547734009041554007539289368639794425390,70000501414317121615603041423473031270704053348484799120622170908882843308378792376337945064114335279,69453588600580915815080210389337966067885551144098161878524779129212522809930649626529115600146509360,8478221260740217808178798779022970282088306034656408832908293872570544716132221515510308365512241,69453588567983864284600744929484535140657401319422172408197277745234659698103180154280445742262890034,70000501414317121494171397985808912387368610767400155246323893428622818979233773882926203657842175539,8478221253777267154218495904828997787088900306506959938958417967407999333074389995177628410162740,4660951427059959954945060913838408801349054398660552980411768471486246755394851219974428247436989207790333493,7780116269236138469208256655205339115406684160244656378222476066948397674536749811005620883656586129303514679,8807608129509460723037408111463374718566766215477346456955138870413302971072968887098035294859237962448744012,568963797081648107744116105017909361805291115988537649543327091703082768701808151426740202019822097247824,7890204202803294778993779033779204347266888237307172014182888511282511947246549395084867659149152935970188900,38944762012251852897356971795590757,69453588510943374530750051231600310133517793523973054157931756718998086458816120131195867397529644734,11539956786797802713372791223446673274222950406565061847548130053485608855299159373406638377823026521355243113151260793421659085402648259,18290423934190685313312473888765201043268982414821175490450003132379575429373725067615300466355911,453161253772615786860900595453995695795534060958221723732155489879687066151087823427962097168799063348844599063981798,69453588510943374470041648349656704608833258054416759034569862340792153900871496263337012692198207260,126335341702677311637977936585144113971172863578196274173300543947623306310136059995991927,1034939118742665313881882988775635105289259347009926507400687652961232217776759271903822196656,69453588510943374045082828176272321819138806901471271082038027495912959414964086611983552563789279231]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2005961275345366065410201041871217813978721880915950463314072791016574180188150518489978879758746279385470156638409950766005945545686617090842186534223795175761295292087371003633175985217433221707217176474609695728894591564935736697973611372553152913217415404364823665782465624356207702988789152368193660062762315846745306588544253716264452820363658233130127168733063919611687276647959516098103941425873623820871722271430851364372239276046464176411940155869718426847329773432792551785459558841165675292362062437767645611239667285381660981834779777049158621192657290859493610207896595184728743890879089000439506590328403083807684299169041056532736271937204034814577552075663232186128056564152162174639838643975545747096792555628449687484832371786842882221026802776392383865529543410204360836452019334438697421648900973229556330009589388650990106667053363619102039268640094815045318095476823724623147563369695206939993661111545958572058358949983177377391883438939910791676302232258151573802163232344255868560501373241094345227781487587447073901216668221130734755019844032129826551884266130183625582587693198923469121743580284674927734562619898583311062082835334863289143376567012293632394726896141369051637934295395269105839607036304875568674927913659706914126808944774463604663367181328112075017783146583408454925587182016895411984296417282355854168457508697891607149515315992280746679713649633838132965362538657829276096720948193492902691050963975887961218678285756693815868985399293836764488527755066462511823479962807167034622071225346296277439246501683551693105554031289383528931706014700489060238761660797206598670103928933211111820659904272756737642318554324892705831053240431846013118762892138965275116580548129422305936793359312829383920551642942794246537762523424540524081984301805918657273821181265739679175521040364988257789900642997807877105430228307992249031868871773759139970997893769972751927563913926226073674980735637627824634719481066211595608980498728963595707045960415820644942982030301925388843062636560687854307770033648582561146392891546572018526251386188051486831535375435296483655340590492421793056800604457824383326526304915051557760663896525790235118760076227518030715941202948853962841768101281211631432372603297497123774799824495024266814066891842041541669470110849225620526028885150716886272530593787328698508133706873885780121616148044575860981781247207204423851410281849083541420055530923214774780996133308830503661432494198467596109913584018155402785112616409899792347537133049797901076318223420509532218309035479951812908275491871479368638071757262642032173503724616098474988278457384911514719911134992947241582839633635352546283370615429897667687176437306488384879591668146421785482645131718548142893563549211877207130427688889293294661147074815715543217747254940787429653165348424274796212506982631483277386931046581715847397092303674364514583232304592480325203209270032918013874304023539539902636)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1075147476746760331226419702482734818470686775672215221094593049350398662591679345464226449822802564460563,1034939117892732805101744382283185869208938488637590762930945057712926792291360281910466162743,69453588515018442162208909352216957871049370297136054695997745584544914359622651825849794392882688065,1034939117892732837668711192044560428023542300699140043697670203156172768823201970475000508483,8478221253777267154218496457009156967460559720695108037436044680162190425283257082400321438855237,126335341539640235770821041774305064713265607962434043645962302973823586910337869140832374,312791155337428334113868204803170608062932988308986723591699443098036022005604842714312605047956228682129871718166650,66690945111269474924948887070644263869151807736138749651824765,1034939118742709781665635162270855417812090247020057546653294477447323408741608417723588653182,33351584065471204604790491547752448028012024147312039767466093792685305984,69453588510943372466649527330770557735237809228513294920699283922982324929726930938260793203464712347,10397353749022646365235137315091764346262684943090346045599,126335341643391761948108055628584087530714954986982483014685108949669018423195598076358904,69453588596499881215306724730360571974600028234410539028245382406430802931295630983902728572731764986,949721224271989559229523554535493679124516568349327119671163642153925019133691173278089556992725459513599,34401264526974030852446775298765061,8478221253777267398773199613232459733095213085456743828200125546777550940585645773324652787118343,116206172975351285749687952205543774874833405106303182273264173732148061910680732047941303651730043144,5651749553596617852719293418274352879943056220097287646536163454182261700168468536525066419494803376821088521,5541661620029094420158990075881393986931888807129333563854772967232767648749706505719628181834533457488883983,4438778868478814139566134179165358026250872105902403163662886658446501910986427354281646272706103939244067055616217166097,2057532671439407640837003047025247892808004436146906955753727076610193386814246690422889394455,8478221253777267154218496457009156968264028742824603175207025726332771726544358579291717856506137,8478221253777267206093353318750344905408091426883281620918838758472100944038704797772270876602680,1034939119228377002912594478819362678837555935221305692153880495286847316172625709978825634105,1034939117892732805100198350650064643306260852730849308992689099281152424753916661082768912698,126335341539640238973231346685127005373967566003312989627186164321110682826255377637683515,1021393056021610034744166594389981443521068712618075574067343160824548119228315020960641467028692067791164,1034939118256998090822469112704062770529768787251957174733064126822773087765859420291117199677,126335341702677311638207096131814894409427533206435941034026459675214901176225440683110719,1034939118742665313882876840249572946474649951854094399065840612653224753440702675392049295680,126335341539640239857194107627346988149316113798838298106204922147190946162568322640621889,126335341539640239857221067574014138789110780813925317736878559291613486735049426250871106,1034939118742709783474886556603920971305386887780806106860637987847957221858133167847231304003,8478221253777267509955316297734079294709377098870086538684643979274394882714801069826045328339269,8478221253777267154218497450928035711697169762922726759036730766539815432127275345311744408006984,949721224271920300006328204237927366665154511223502230499558149857354999312643033731429082768135740830025,1021393056021679293967361907620506612050125571726430966208275549437373296342357321844148049952541331534154,1034939118742665313878901380433928247088516968271894311338814579290383272245477249721452048715,131243521708234492729837871336232673360292966901805970437828184654371353979357300697249046325973070157,1034939118256998090822468923979495368345737192267426631823289810214071365586606782445432975695,15421794621538114623728369930789255656851436211896833732947769729870969598862862430544,8478221260739914251331240952416001173038332684402567981206580057240054071043055872977413383237969,1023632800763787838954723799505733057931767778611610123106008178357563583571210115855817709732715057754450,69453588510943374530735226225785572935919109676730675586925111840216294647676399391299336909768208723,126322207577478186577054108210945675203174672382091630737345392901328367832573014957953158731496796501,10073614885225475727111918811985123697212256983731277883847652059283793473283138079747090943948246411137626455,2562385145275783352007508938533030649776230456991383223186809548372724745500771294858178826307717255473125021049046544729,1128900803646213904529039255703754994403384871794121299740869604180585095136200448777296529204359955853659,76965850955982166868667076596751253993662724242307940040960337100877073995820001788412955784157140885396604957021,1021393056021610034744166594358314795435657575058536242169864014484346498269812725232771389056949759881567,1034939117892732806911437488382443608230433019281001207229692014601494162537790544183822496097,15421794621538115109037029624649250742552774421261456736170521126210420407167438926178,8478221253777267398771389920139840446279310792603556818340733995942732279866811603717350376976739,1075146929833946595020740559386810003879432645498177551355958062070022109879376177468347010645528722649444,8807608129509460633406830142030192414192796668853225903452584885456418690886361414451929738556093233488834917,4660951425692861465697639681800529810580539070826767320577783843925924279221674564911897679634625541930332518,8478221264719350075083030402567224365924166870152551216210559026334608603517736558440789334667623,137805273882594469735610221799103381638459209936476713013374839459865467696591704813099297822824575336,131243521708241455376601465772635462493703380791943448225300220588054220030169540199272495036787437929,1075147476746760331226419650600641834575698963698440750639733782804053288828001159181112741250566304412010,1077386674576034768652660494415348113621701800149636169672073993667107197076364986488976189754393040630123,1034939117892732806911437488382444210881251447794048181124957345542231884917448124122741715308,16020945858162050414479072428982478654433518175368848444729187032445325914583594622656922349842797,568963797248530267937629328201810002678646030576031090872709783138667405726284127430907196958658594451822,8478221260739914251297769801620839460298706696548494132810077095073232253007916202786676245901679,568963797248530267937629328201810002678646030575957519112664235271274191470844960707415762221312050835825,37684467385195907011783562635383413898663589912955006929819185281082871185659403354689886296206833400889983165362825842504051,291097155236844675585006826581853124594358500716894622791258949100649132441359652372856682881735349519453678473359525929703027061,4337685633254643532393706445571707299513959466204401793306467671613913220680419975646271873303211974158661421175968739703,951960969014077732861443704467814603774635257443075338331820137448904376972669331339017976205833836540283,299838398012599802090762718,4660951425692861327158302497425265874337459738884570360790389994670061623404692457858857713405138873822065150,8478221260242469368348903538501949431565537661539453013249528921030316329662163444349418009539071]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 11057625042565312031119902340711269039351644514356918612839456368105678357461489133274663758663396905267584044969934828580609395082907908890646987657936419311083135733361577706598628356423052282982474466113679709567985302275259745184106207144633930595726305902198913016878911850470522743625961988461319946621550300269385978649735964427564389441245930871778905218027351801948110109551266140327866597011899878812599475838692395951530698237639061826867774045644896332701342617488058906121093271448442536426085063265052578603021380376416160601598644431173872018908311222816058850947683749734301870881725544866303730895915429847167877914790685491906592716087030573541006782954897292685590424830367230830189824284791199138598019032062256848608777917288565990312407205523805804029931636871231257789533137517384531433400738323827191974334653027987235049720073187778625447066266438361760721502565952049070113940561886507815404462428075571575140945075419947133504084854097559570713052303183548015204598397766151440516774454815375240960817502690769730364526104527452827965185899477660025463159837021809975052214641448757662250360339041135354076714830126768255259199922479297472574144317161354628230291697221552787544975083887853032846018295777545821513460370940232350070127591040282656630342722424737229005340549977204529741600135877099927807023398293060352187741636638943507750322177905644393007022348545988653960604050665875948981643024902133076707110417442021952172387295349222226046598571221458672557795755571475530587018857534650642046380979862559126811502839419359645670241072165304109666295414914954588767843595356310964340644301265736799276396496765862211165589001288419812976857435555630533766952790420445216981065863744698709192495229825472996081402909946807847705850429253546341167699996218912383741797340378482867726307183133244222038186724714742882505727377512876477884147793619296407302722402637855421758063017493740593374784979424749454016064881066816500699749755253081523278593886497845221383237657875960069755708969721970767565028034961295234545542881468079458576132013362034902614971204181419002903691502944870278846323780507042544674916217024002960893931123022840210803523307557113350443778197657495944634333560516213159945447354495262096642485732438182651329594929337697011252298388993919472518962744107449959525266679737397214230749837075442754852526082878118022178209041221658379124792165799539073042776459326134021845717417478240069922820061445641406923364408552040207581923735395372478095278623989801030801628935857517124919643706784227204834422435875626097664375624213988065907502697351665696694547430537852806038626187529951190785240571816854852536466356493586502847454871229076285267858811583973181005051122666991881060884324694397822298443538422078664100360415647801688099702312919230116635607830239870145316803754227086743382625325449244074157217786536932035503064202881053291900629115749305098714066936938294143076204330109729311168585292664108977785684680417901639915329791523593374236998164927663039195999405816122381196513692748958264140190771949247028980205691157036154601630866114904474990685692890936008228297891265938178118674647384759780000215802573888589066631084141759496882730485142947383445407481609500388636232370915764632829004743309)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [126335341539640235991676924871603449202153033499637994168307088343503690996044912956388157,13631037137354113817211165375476549,126322207577472715899962649860394992302278041078890067974418547923726781353362156778876523247130751816,568963797248530267937629328203619695906073278853614393756948789485447819463306308720232315710351740089161,568963797248530267936111551433515251080456832396744928131204437687768199462918539488296825330088179512142,126335341539640235991676946263765467783929279847117739333358629929644335654033368364987217,15421794621538114623728369930789255656852016156495906556054804213067913991152719737772,126335341539640234997771531040427619240983618294011458684239511709206998894184624021418976,568963797081648106749226761530623661292180336881102735262624356580737967039193841637015877932584234234879]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1007058767175121979651948311391425311311267576390735141606942416714448355164987607716734789944913174637596651950914305477020373893426640933038379616260018214624220915442402098052447324632787085318298748043519524210630990356773500734729234561491958839327722088393678872654692690723693465468182830454118967253633029773834846885318544502686131493490264242923382896899437873345950243445045865535606823666584798141385627266753984538405555271454814014248290119749249892029908679125123806955311440558670206106235704632924581961325534654237971989493337611469440735638418302111305989891583662813094379311149235927571123709339730738093423786121814411894054762565059330160816679069370639864448254478292999835398752373193743559464070748148043518020103890400406627005378415936249381412098950751767944150324431392248767907806503968551206337599650116772442119479096505104245885780606547427810588620332433705835509286852658195833760468095537312798812162326276274826002108995588448592119419887147417776258267368248622646491573297024793076958083659575176321427130561278316690498447161811917651273911760914237564811545226126798865834639468390959902744542413132028053768161317928635729725163700984015728101603494769077501134926815266364087990823303769252750730597319315082479821183568643050173136148904546065059704917780250869155201688052335067006583207714895806141097621773505516932472266440138261794872859863812949244486879855231180865773986364519732496441672843917711560389012035661780093156576958286636036931889919635031930428586721748940352333229872891738886375015767968802771491219074327060253823314787174432691798682010105684793149627868579958892123223423331722097998912486790101054847882108219215323277335007045084332299958613624501359831078881125483910090352831482715024722388257867623517450914935424528122363850947381564020550871201949549585347607085806073094515133373302313070181366798276401432938065358820755840019477755012247218171707839539813749980568727199376193037300594293204278510824491902709147852566328486160133998107261536231478126567084791023114709559292923451714536530243560805993816265308729443938756563991449897004843329691269544248855766165965333522582501973431981484330848074593963929903653534032808603371434051997212734726958656817630009378629150847857454571560738696632650836336164370019631310585342412951602714244573736538044734778243068614168144512427322706982854341669705290789785650140479794627551854145056269318598419897291895649858424146444322179096548239317570454507855277942263181954019866004398077886484712044028988394019319678750285062104938488181957484265060948044228263282061060318893427362998541607097955230390720061920197901318049399810138902059537907520454926182003213599036513443706991922382948402465825352161384974430817699796204506728671558329410422828502688325782927481885706538056168199503613819296078365255582896548801214905895435732523569426954788536366588)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1882543288761976882779342032567047809674247581801038614426289856639213759742719093]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 118 s18 13312 (Replay.Compact.unpack 118 13312 122022695372322642833531604030361285269920607150309384689771484697235124278970468561521610336675595125722781082244559356367581468084867988327395398908824085411295261641386054064294642021890839055083071768058972470403857296345538648603340084425706138219620171220768171452731372174028631730935950532619495542830051906845667502252838469832716204697966917456330110177534040220103028647537847791136234898414102296271369819283563519829536837409519575039896306186333885238147592819977045052870491940670359908833283429516742533294051880574234698473746723191832089543400237553288628601823732334347031422831576696992160006219517466489935617874772)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634385749453036418888525644347315182339489138487281137811464 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13429
  rw [show get s19 13429 = 32566525367594646634385749453036418888525644347315182339489138487281137811464 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634385749453036418888525644347315182339489138487281137811464)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b16 : f 16 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634385749453036418888525644347315182339489138487281137811464 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634385749453036418888525644347315182339489138487281137811464 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=18 ∨ z.val=27 ∨ z.val=33 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=72 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b16,b20,b22,b32,b36,b49,b61,b63,b65,b76,b77,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b16 : total t p u 16 = true := by
    have eq : total t p u 16 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  exact block27 (total t p u) result b1 b8 b9 b13 b16 b20 b22 b32 b36 b49 b61 b63 b65 b76 b77 b86 b112 b113 b125 b127
