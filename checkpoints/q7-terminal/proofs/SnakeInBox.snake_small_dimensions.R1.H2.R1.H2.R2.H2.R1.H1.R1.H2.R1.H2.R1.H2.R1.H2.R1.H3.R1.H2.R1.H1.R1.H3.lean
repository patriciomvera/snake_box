import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 37933755179011) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4374789) (leaf 8246941245443)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 13745036271623)))) (.fork (.fork (leaf 13745036271621) (leaf 653673446877058986333161201668)) (.fork (leaf 653673446877058986333161201670) (.fork (leaf 653673446877058986332691415044) (leaf 18143619719177))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227337) (leaf 4342025)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 42334217707533))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 25839664226311))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823)))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 4292879) (.fork (leaf 44532435656719) (leaf 79720028971021))))) (.fork (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 64327134912533))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 65426780774423) (.fork (leaf 84118612418583) (leaf 48930482233365)))) (.fork (.fork (leaf 84114854322197) (.fork (leaf 48929945329673) (leaf 84118612418581))) (.fork (leaf 84116465000473) (.fork (leaf 84118612484121) (leaf 84118612418569))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85214231765019) (leaf 85216110813211)) (.fork (leaf 85216110829595) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 51129505521691))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4325661) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 52229017165851)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18144022437905) (leaf 18143888220177)) (.fork (leaf 713101823203226734181090525200) (.fork (leaf 713101823203226734181224742928) (leaf 713101823203226734181224775704)))) (.fork (.fork (leaf 4227361) (leaf 4342049)) (.fork (leaf 4374817) (.fork (leaf 54428308889603) (leaf 54428443107331))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428711542787) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 56628540203047) (leaf 727958917284660587363893002246)))) (.fork (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 4374823))) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4358443) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4374829))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695672337))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 98410250559539) (.fork (leaf 98414008655923) (leaf 31339772813363)))) (.fork (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528305684533) (leaf 4243765)) (.fork (leaf 4374837) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 66528439902263) (.fork (leaf 4210999) (leaf 31339772813337))))) (.fork (.fork (.fork (leaf 66524279136309) (leaf 66524279136281)) (.fork (leaf 66524279119897) (.fork (leaf 67624193450011) (leaf 67623924883483)))) (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823216705591) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 4399639)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 55531042086981))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 802244385921482852506127581188) (.fork (leaf 802244386511814693861076803650) (leaf 51132995575877)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4309317))) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 807196751205662003570263212038))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 807196751205625974773244248070) (leaf 4211015)) (.fork (leaf 4276551) (.fork (leaf 50033081294923) (leaf 58829174317131)))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132458688581) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4342093)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391245) (leaf 52232104534087)) (.fork (leaf 61028197556239) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 62127843434573))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523155985) (leaf 62127843434513)) (.fork (leaf 62127843418129) (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 836910939368709852820780105746) (.fork (leaf 48934106603603) (leaf 4211027))) (.fork (leaf 4391251) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557165278745624596))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507588)) (.fork (leaf 66528305946709) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865689)) (.fork (leaf 851768032564776548909739212824) (.fork (leaf 4342105) (leaf 51133398212635)))) (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725718605901)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 861672762837928402911926845468)))) (.fork (.fork (leaf 4325725) (leaf 4391261)) (.fork (leaf 69825364418639) (.fork (leaf 69825364353055) (leaf 4366867))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124801751228515) (leaf 124801348558915)) (.fork (leaf 124801751244899) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708)) (.fork (leaf 4243813) (.fork (leaf 57731273482279) (leaf 61029808365607)))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4276583)) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 891386950410702958152473182248))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926621089897) (leaf 4391273)) (.fork (leaf 61030076801099) (.fork (leaf 67627146567755) (leaf 62129722712109)))) (.fork (.fork (leaf 59930564993069) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 59930162339885) (leaf 68726792233005))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 69826438324271) (leaf 69826438094895)) (.fork (leaf 70927023743087) (.fork (leaf 62129454063665) (leaf 911196409186092209084383756336))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 40, 24] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391281) (leaf 64329148555315)) (.fork (leaf 68727597867123) (.fork (leaf 64329148440629) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 69827109511283)) (.fork (leaf 66528440377431) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440148023)) (.fork (leaf 69826975260727) (.fork (leaf 70927023808631) (leaf 70926621122649)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (leaf 137997098901563) (.fork (leaf 137997233119347) (leaf 137997233119339))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4391293) (leaf 70927023824959))))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 69826438225983) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))) (.fork (.fork (leaf 4235779) (leaf 4325759)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023808625)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889590897) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110512261243017) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113811198713999)))) (.fork (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 131405532487823))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 88520417943569))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 119311307055253)))) (.fork (.fork (leaf 134704470073493) (leaf 4424085)) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 87421443301511))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118207768879239)) (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 119311441272983) (leaf 4522391)))) (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320841352) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 123705863954585)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 123705863938201) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 141302345244833) (leaf 124805644050563))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125905692565637))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 127004935774343))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4506023) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4571561) (leaf 129204361732267)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 97318390243373)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 105015105871919) (.fork (leaf 131403384938639) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526761))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 1074605100974805312646807699506))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4522419)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 136901614182553) (leaf 105016045559963)) (.fork (leaf 105015911276699) (.fork (leaf 138001528610971) (leaf 106115557187757))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 95, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139100906021037) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139100905971885)))) (.fork (.fork (leaf 106115691405487) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902))) (.fork (leaf 1104319288916514748262704726078) (.fork (leaf 4407743) (leaf 4456895))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489663) (leaf 4522431)) (.fork (leaf 141300197744829) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 117111747322053) (leaf 125907840344261))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125908377182341) (leaf 1119166712108040132263515553860)))) (.fork (.fork (leaf 114912724066501) (leaf 119311307448517)) (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4587973))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [106, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (leaf 119311441666247) (.fork (leaf 4473287) (leaf 4587975))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 128107668906183)) (.fork (leaf 128107132035269) (.fork (leaf 128107668906181) (leaf 128107668906121)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4587979) (leaf 121509793849541)))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981)))) (.fork (.fork (leaf 122609439695047) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (leaf 122609439662223) (.fork (leaf 131406606491791) (leaf 1143928535577245169356555534414))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 114912858317001) (leaf 123709085573325))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (leaf 141303419248849)) (.fork (leaf 121510330671253) (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 123709890961621) (leaf 136905641107669)))) (.fork (.fork (leaf 4473301) (.fork (leaf 135804653068487) (leaf 122609976533143))) (.fork (leaf 123710025179351) (.fork (leaf 123709622509781) (leaf 119311441764553))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 122610379350171)))) (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890977997)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103322218715) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 141304224555229) (leaf 123710025195727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 4407775) (leaf 141302345490653)))) (.fork (.fork (leaf 123710025179297) (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960))) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 129207986053219) (leaf 129208120270947)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134705812644067) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 132506789404873))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520)) (.fork (leaf 4473321) (.fork (leaf 138004750229731) (leaf 131407411962059)))) (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 139104127639725) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590573)) (.fork (leaf 139104127393965) (.fork (leaf 132507192090799) (leaf 132507192058031)))) (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 1223161534459014884902751813742) (leaf 4407791)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456943) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))) (.fork (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451))) (.fork (leaf 134706483716307) (.fork (leaf 134706483716275) (leaf 139104933028083))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 139104664576181)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 139104664461525)) (.fork (leaf 139104664330421) (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983342708))))) (.fork (.fork (.fork (leaf 141304224751861) (leaf 4473333)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4555255) (leaf 4588023)))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4588025) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (.fork (leaf 139105067163835) (leaf 139105067163771))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 138004481663099) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4432411))) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224751809))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250849) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1267728283084220674327277207680) (.fork (leaf 4489729) (leaf 4522497))))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297))) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 84122370514961))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 98416558759961) (.fork (leaf 99516070404121) (leaf 118207768354841)))) (.fork (.fork (leaf 137998977949721) (.fork (leaf 118209513185331) (leaf 9664815120))) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12885426187))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 11 42 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 24 42 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12886040640) (leaf 548875)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 16107044875) (leaf 16107266160))))) :=
  ⟨⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩,⟨(jointC h 4 1 32 0 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 9866182672) (.fork (leaf 10939924496) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 113259361976336))) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056))))) :=
  ⟨⟨⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 12886106176) (leaf 13422977096)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 548899) (leaf 1335363)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 8 1 59 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 32 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 105564793733166))))) :=
  ⟨⟨⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356))))) :=
  ⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩,⟨(jointC h 22 0 61 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 105565330604086))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 131953610063926) (leaf 138550679928886)))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 112163071557696) (leaf 113262583201856)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) :=
  ⟨⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 16913031292) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 131954818023496))))) :=
  ⟨⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 59 0 (by decide)),⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩,⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 138551887888456)) (.fork (leaf 131955086458956) (.fork (leaf 138552156323916) (leaf 116562057658446)))) (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 138552827412566) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3088395)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 38 0 59 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121291) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481739)))) (.fork (.fork (leaf 3530891) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3776523))))) :=
  ⟨⟨⟨(endpointC h 4 1 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776651) (leaf 3940491)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 20737818640)))) (.fork (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848))) (.fork (leaf 25703874576) (.fork (leaf 27448705040) (leaf 28522446864))))) :=
  ⟨⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩,⟨(endpointC h 7 0 62 0 (by decide)),⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 30938365968) (leaf 31072583696)))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 2482323) (.fork (leaf 2744467) (leaf 3022995))))) :=
  ⟨⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 8 1 22 0 (by decide)),⟨(endpointC h 8 1 38 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3481747)))) (.fork (.fork (leaf 3580051) (.fork (leaf 3678355) (leaf 3743891))) (.fork (leaf 3842195) (.fork (leaf 3940499) (leaf 4071571))))) :=
  ⟨⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 35 1 (by decide))⟩⟩,⟨(endpointC h 8 1 41 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4137107) (leaf 4169875)) (.fork (leaf 2465827) (.fork (leaf 3022883) (leaf 3023011)))) (.fork (.fork (leaf 3088419) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3481763) (leaf 3514531))))) :=
  ⟨⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩,⟨(endpointC h 16 0 21 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 11 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530915) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3776547)))) (.fork (.fork (leaf 3776675) (.fork (leaf 3940515) (leaf 4071587))) (.fork (leaf 4137123) (.fork (leaf 24764596270) (leaf 25301467182))))) :=
  ⟨⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 30133305390)))) (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 32280789038) (.fork (leaf 33891401774) (leaf 20872331316))))) (.fork (.fork (.fork (leaf 22348726324) (leaf 22482944052)) (.fork (leaf 23019814964) (.fork (leaf 24764645428) (leaf 25301516340)))) (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 27448999988) (.fork (leaf 28522741812) (leaf 30133354548)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 38 0 (by decide))⟩,⟨(endpointC h 25 0 42 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 11 1 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 32280838196) (leaf 33891450932)))) (.fork (.fork (leaf 24764661814) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 30133370934))))) :=
  ⟨⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 38 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938677302) (leaf 32280854582)) (.fork (leaf 18322292800) (.fork (leaf 20335558720) (leaf 20738211904)))) (.fork (.fork (leaf 20872429632) (.fork (leaf 22348824640) (leaf 22483042368))) (.fork (leaf 22885695552) (.fork (leaf 23019913280) (leaf 24764743744))))) :=
  ⟨⟨⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 26 0 (by decide)),⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩⟩,⟨(endpointC h 31 0 41 0 (by decide)),⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301614656) (leaf 25570050112)) (.fork (leaf 25704267840) (.fork (leaf 26912227392) (leaf 27449098304)))) (.fork (.fork (leaf 28522840128) (leaf 30133452864)) (.fork (leaf 30670323776) (.fork (leaf 30938759232) (leaf 31072976960))))) :=
  ⟨⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩,⟨(endpointC h 31 0 62 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31475630144) (leaf 32280936512)) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34159984704)))) (.fork (.fork (leaf 2728003) (.fork (leaf 2793539) (leaf 2809923))) (.fork (leaf 3022915) (.fork (leaf 3023043) (leaf 3088451))))) :=
  ⟨⟨⟨(endpointC h 31 0 41 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 37 0 (by decide)),⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩⟩,⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121219) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350595) (leaf 3350723)))) (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3579971) (.fork (leaf 3678275) (leaf 3678403))))) :=
  ⟨⟨⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 0 11 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 0 25 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3743811) (leaf 3743939)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3940419)))) (.fork (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619))) (.fork (leaf 4137027) (.fork (leaf 17517051976) (leaf 20201406536))))) :=
  ⟨⟨⟨(endpointC h 32 0 35 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩,⟨(endpointC h 32 0 59 1 (by decide)),⟨(endpointC h 35 0 1 0 (by decide)),(endpointC h 35 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335624264) (leaf 20872495176)) (.fork (leaf 24764809288) (.fork (leaf 25301680200) (leaf 25570115656)))) (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 28925558856) (.fork (leaf 29328212040) (leaf 30133518408))))) (.fork (.fork (.fork (leaf 30938824776) (leaf 32281002056)) (.fork (leaf 33354743880) (.fork (leaf 33891614792) (leaf 24764842060)))) (.fork (.fork (leaf 28522938444) (leaf 30133551180)) (.fork (leaf 30670422092) (.fork (leaf 20335673422) (leaf 24764858446)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩,⟨(endpointC h 37 0 35 1 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570164814) (leaf 25704382542)) (.fork (leaf 26912342094) (.fork (leaf 27449213006) (leaf 28522954830)))) (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 32281051214) (.fork (leaf 24764907604) (leaf 26912391252))))) :=
  ⟨⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 62 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 47 1 (by decide)),⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 32281100372) (.fork (leaf 24764923990) (leaf 26912407638)))) (.fork (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 32281116758))) (.fork (leaf 18322686064) (.fork (leaf 20335951984) (leaf 20738605168))))) :=
  ⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 41 0 47 1 (by decide)),⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22349217904) (leaf 25302007920)) (.fork (leaf 25570443376) (.fork (leaf 25704661104) (leaf 26912620656)))) (.fork (.fork (leaf 27449491568) (leaf 28523233392)) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 30939152496))))) :=
  ⟨⟨⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 61 0 (by decide)),⟨(endpointC h 55 0 62 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31073370224) (leaf 32281329776)) (.fork (leaf 32549765232) (.fork (leaf 34160377968) (leaf 22483501176)))) (.fork (.fork (leaf 24765202552) (.fork (leaf 25570508920) (leaf 26912686200))) (.fork (leaf 28523298936) (.fork (leaf 30133911672) (leaf 30670782584))))) :=
  ⟨⟨⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 49 1 (by decide)),⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 61 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩,⟨(endpointC h 59 0 19 1 (by decide)),⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30939218040) (leaf 32281395320)) (.fork (leaf 18322784380) (.fork (leaf 20336050300) (leaf 20872921212)))) (.fork (.fork (leaf 22483533948) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 26107412604))))) :=
  ⟨⟨⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (.fork (leaf 28925984892) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 31073468540))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 37933755179011) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4374789) (leaf 8246941245443)))))) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 13745036271623)))) (.fork (.fork (leaf 13745036271621) (leaf 653673446877058986333161201668)) (.fork (leaf 653673446877058986333161201670) (.fork (leaf 653673446877058986332691415044) (leaf 18143619719177))))) (.fork (.fork (.fork (leaf 4227337) (leaf 4342025)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 42334217707533))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 25839664226311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823)))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 4292879) (.fork (leaf 44532435656719) (leaf 79720028971021))))) (.fork (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113)))))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 64327134912533))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 65426780774423) (.fork (leaf 84118612418583) (leaf 48930482233365)))) (.fork (.fork (leaf 84114854322197) (.fork (leaf 48929945329673) (leaf 84118612418581))) (.fork (leaf 84116465000473) (.fork (leaf 84118612484121) (leaf 84118612418569)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231765019) (leaf 85216110813211)) (.fork (leaf 85216110829595) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 51129505521691))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4325661) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 52229017165851)))))) (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 18143888220177)) (.fork (leaf 713101823203226734181090525200) (.fork (leaf 713101823203226734181224742928) (leaf 713101823203226734181224775704)))) (.fork (.fork (leaf 4227361) (leaf 4342049)) (.fork (leaf 4374817) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 56628540203047) (leaf 727958917284660587363893002246)))) (.fork (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 4374823))) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4358443) (.fork (leaf 95111044505643) (leaf 95110776053797)))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4374829)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695672337))))) (.fork (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 98410250559539) (.fork (leaf 98414008655923) (leaf 31339772813363)))) (.fork (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528305684533) (leaf 4243765)) (.fork (leaf 4374837) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 66528439902263) (.fork (leaf 4210999) (leaf 31339772813337))))) (.fork (.fork (.fork (leaf 66524279136309) (leaf 66524279136281)) (.fork (leaf 66524279119897) (.fork (leaf 67624193450011) (leaf 67623924883483)))) (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373)))))) (.fork (.fork (.fork (.fork (leaf 69823216705591) (leaf 69823216672815)) (.fork (leaf 69823216672799) (.fork (leaf 69823216607263) (leaf 4399639)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 802244385921482852506127581188) (.fork (leaf 802244386511814693861076803650) (leaf 51132995575877)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4309317))) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 807196751205662003570263212038))))))) (.fork (.fork (.fork (.fork (.fork (leaf 807196751205625974773244248070) (leaf 4211015)) (.fork (leaf 4276551) (.fork (leaf 50033081294923) (leaf 58829174317131)))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132458688581) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4342093)))))) (.fork (.fork (.fork (.fork (leaf 4391245) (leaf 52232104534087)) (.fork (leaf 61028197556239) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)) (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 62127843434573))))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 62127843434513)) (.fork (leaf 62127843418129) (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 836910939368709852820780105746) (.fork (leaf 48934106603603) (leaf 4211027))) (.fork (leaf 4391251) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557165278745624596)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507588)) (.fork (leaf 66528305946709) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865689)) (.fork (leaf 851768032564776548909739212824) (.fork (leaf 4342105) (leaf 51133398212635)))) (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725718605901)))))) (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 861672762837928402911926845468)))) (.fork (.fork (leaf 4325725) (leaf 4391261)) (.fork (leaf 69825364418639) (.fork (leaf 69825364353055) (leaf 4366867))))) (.fork (.fork (.fork (leaf 124801751228515) (leaf 124801348558915)) (.fork (leaf 124801751244899) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))) (.fork (leaf 4391267) (.fork (leaf 59930430972003) (leaf 64328477483107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708)) (.fork (leaf 4243813) (.fork (leaf 57731273482279) (leaf 61029808365607)))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4276583)) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 891386950410702958152473182248))))) (.fork (.fork (.fork (leaf 70926621089897) (leaf 4391273)) (.fork (leaf 61030076801099) (.fork (leaf 67627146567755) (leaf 62129722712109)))) (.fork (.fork (leaf 59930564993069) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 59930162339885) (leaf 68726792233005)))))) (.fork (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 69826438324271) (leaf 69826438094895)) (.fork (leaf 70927023743087) (.fork (leaf 62129454063665) (leaf 911196409186092209084383756336))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391281) (leaf 64329148555315)) (.fork (leaf 68727597867123) (.fork (leaf 64329148440629) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 69827109511283)) (.fork (leaf 66528440377431) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440148023)) (.fork (leaf 69826975260727) (.fork (leaf 70927023808631) (leaf 70926621122649)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (leaf 137997098901563) (.fork (leaf 137997233119347) (leaf 137997233119339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4391293) (leaf 70927023824959))))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 69826438225983) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))) (.fork (.fork (leaf 4235779) (leaf 4325759)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023808625)))))) (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113811198713999)))) (.fork (.fork (leaf 985462537371051437238592258062) (.fork (leaf 114912857825423) (leaf 131405532487823))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 88520417943569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 119311307055253)))) (.fork (.fork (leaf 134704470073493) (leaf 4424085)) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118207768879239)) (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 119311441272983) (leaf 4522391)))) (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481320841352) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 123705863954585)))))) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 123705863938201) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 141302345244833) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125905692565637))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 127004935774343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4506023) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4571561) (leaf 129204361732267)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 97318390243373)))))) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 105015105871919) (.fork (leaf 131403384938639) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526761)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 1074605100974805312646807699506))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4522419)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))))) (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 136901614182553) (leaf 105016045559963)) (.fork (leaf 105015911276699) (.fork (leaf 138001528610971) (leaf 106115557187757))))) (.fork (.fork (.fork (leaf 139100906021037) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139100905971885)))) (.fork (.fork (leaf 106115691405487) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902))) (.fork (leaf 1104319288916514748262704726078) (.fork (leaf 4407743) (leaf 4456895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489663) (leaf 4522431)) (.fork (leaf 141300197744829) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 117111747322053) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125908377182341) (leaf 1119166712108040132263515553860)))) (.fork (.fork (leaf 114912724066501) (leaf 119311307448517)) (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4587973))))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (leaf 119311441666247) (.fork (leaf 4473287) (leaf 4587975))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 128107668906183)) (.fork (leaf 128107132035269) (.fork (leaf 128107668906181) (leaf 128107668906121)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690)))))) (.fork (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4587979) (leaf 121509793849541)))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981)))) (.fork (.fork (leaf 122609439695047) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (leaf 122609439662223) (.fork (leaf 131406606491791) (leaf 1143928535577245169356555534414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 114912858317001) (leaf 123709085573325))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741)))))) (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (leaf 141303419248849)) (.fork (leaf 121510330671253) (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564))))) (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 123709890961621) (leaf 136905641107669)))) (.fork (.fork (leaf 4473301) (.fork (leaf 135804653068487) (leaf 122609976533143))) (.fork (leaf 123710025179351) (.fork (leaf 123709622509781) (leaf 119311441764553)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 122610379350171)))) (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890977997)))))) (.fork (.fork (.fork (.fork (leaf 139103322218715) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 141304224555229) (leaf 123710025195727))))) (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025097375)) (.fork (leaf 1183547452574598831010953281630) (.fork (leaf 4407775) (leaf 141302345490653)))) (.fork (.fork (leaf 123710025179297) (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960))) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))))) (.fork (.fork (.fork (leaf 129207986053219) (leaf 129208120270947)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 132506789404873))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520)) (.fork (leaf 4473321) (.fork (leaf 138004750229731) (leaf 131407411962059)))) (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 139104127639725) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590573)) (.fork (leaf 139104127393965) (.fork (leaf 132507192090799) (leaf 132507192058031)))) (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 1223161534459014884902751813742) (leaf 4407791)))))) (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249)))) (.fork (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451))) (.fork (leaf 134706483716307) (.fork (leaf 134706483716275) (leaf 139104933028083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 139104664576181)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 139104664461525)) (.fork (leaf 139104664330421) (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983342708))))) (.fork (.fork (.fork (leaf 141304224751861) (leaf 4473333)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4555255) (leaf 4588023)))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4588025) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (.fork (leaf 139105067163835) (leaf 139105067163771))))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 138004481663099) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4432411))) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224751809)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250849) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1267728283084220674327277207680) (.fork (leaf 4489729) (leaf 4522497))))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051))))) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297))) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 84122370514961))))) (.fork (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 98416558759961) (.fork (leaf 99516070404121) (leaf 118207768354841)))) (.fork (.fork (leaf 137998977949721) (.fork (leaf 118209513185331) (leaf 9664815120))) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12885426187)))))) (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 548875)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 9866182672) (.fork (leaf 10939924496) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 113259361976336))) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 12886106176) (leaf 13422977096)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 548899) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 105564793733166))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 105565330604086))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 131953610063926) (leaf 138550679928886)))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 112163071557696) (leaf 113262583201856)))))) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 16913031292) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 131954818023496)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 138551887888456)) (.fork (leaf 131955086458956) (.fork (leaf 138552156323916) (leaf 116562057658446)))) (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 138552827412566) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3088395)))))) (.fork (.fork (.fork (.fork (leaf 3121291) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481739)))) (.fork (.fork (leaf 3530891) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3743883) (leaf 3776523))))) (.fork (.fork (.fork (leaf 3776651) (leaf 3940491)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 20737818640)))) (.fork (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848))) (.fork (leaf 25703874576) (.fork (leaf 27448705040) (leaf 28522446864))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 30938365968) (leaf 31072583696)))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 2482323) (.fork (leaf 2744467) (leaf 3022995))))) (.fork (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3481747)))) (.fork (.fork (leaf 3580051) (.fork (leaf 3678355) (leaf 3743891))) (.fork (leaf 3842195) (.fork (leaf 3940499) (leaf 4071571)))))) (.fork (.fork (.fork (.fork (leaf 4137107) (leaf 4169875)) (.fork (leaf 2465827) (.fork (leaf 3022883) (leaf 3023011)))) (.fork (.fork (leaf 3088419) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3481763) (leaf 3514531))))) (.fork (.fork (.fork (leaf 3530915) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3776547)))) (.fork (.fork (leaf 3776675) (.fork (leaf 3940515) (leaf 4071587))) (.fork (leaf 4137123) (.fork (leaf 24764596270) (leaf 25301467182))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 30133305390)))) (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 32280789038) (.fork (leaf 33891401774) (leaf 20872331316))))) (.fork (.fork (.fork (leaf 22348726324) (leaf 22482944052)) (.fork (leaf 23019814964) (.fork (leaf 24764645428) (leaf 25301516340)))) (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 27448999988) (.fork (leaf 28522741812) (leaf 30133354548)))))) (.fork (.fork (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 32280838196) (leaf 33891450932)))) (.fork (.fork (leaf 24764661814) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 30133370934))))) (.fork (.fork (.fork (leaf 30938677302) (leaf 32280854582)) (.fork (leaf 18322292800) (.fork (leaf 20335558720) (leaf 20738211904)))) (.fork (.fork (leaf 20872429632) (.fork (leaf 22348824640) (leaf 22483042368))) (.fork (leaf 22885695552) (.fork (leaf 23019913280) (leaf 24764743744))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301614656) (leaf 25570050112)) (.fork (leaf 25704267840) (.fork (leaf 26912227392) (leaf 27449098304)))) (.fork (.fork (leaf 28522840128) (leaf 30133452864)) (.fork (leaf 30670323776) (.fork (leaf 30938759232) (leaf 31072976960))))) (.fork (.fork (.fork (leaf 31475630144) (leaf 32280936512)) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34159984704)))) (.fork (.fork (leaf 2728003) (.fork (leaf 2793539) (leaf 2809923))) (.fork (leaf 3022915) (.fork (leaf 3023043) (leaf 3088451)))))) (.fork (.fork (.fork (.fork (leaf 3121219) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350595) (leaf 3350723)))) (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3579971) (.fork (leaf 3678275) (leaf 3678403))))) (.fork (.fork (.fork (leaf 3743811) (leaf 3743939)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3940419)))) (.fork (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619))) (.fork (leaf 4137027) (.fork (leaf 17517051976) (leaf 20201406536)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20335624264) (leaf 20872495176)) (.fork (leaf 24764809288) (.fork (leaf 25301680200) (leaf 25570115656)))) (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 28925558856) (.fork (leaf 29328212040) (leaf 30133518408))))) (.fork (.fork (.fork (leaf 30938824776) (leaf 32281002056)) (.fork (leaf 33354743880) (.fork (leaf 33891614792) (leaf 24764842060)))) (.fork (.fork (leaf 28522938444) (leaf 30133551180)) (.fork (leaf 30670422092) (.fork (leaf 20335673422) (leaf 24764858446)))))) (.fork (.fork (.fork (.fork (leaf 25570164814) (leaf 25704382542)) (.fork (leaf 26912342094) (.fork (leaf 27449213006) (leaf 28522954830)))) (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 32281051214) (.fork (leaf 24764907604) (leaf 26912391252))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 32281100372) (.fork (leaf 24764923990) (leaf 26912407638)))) (.fork (.fork (leaf 30133633110) (.fork (leaf 30938939478) (leaf 32281116758))) (.fork (leaf 18322686064) (.fork (leaf 20335951984) (leaf 20738605168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22349217904) (leaf 25302007920)) (.fork (leaf 25570443376) (.fork (leaf 25704661104) (leaf 26912620656)))) (.fork (.fork (leaf 27449491568) (leaf 28523233392)) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 30939152496))))) (.fork (.fork (.fork (leaf 31073370224) (leaf 32281329776)) (.fork (leaf 32549765232) (.fork (leaf 34160377968) (leaf 22483501176)))) (.fork (.fork (leaf 24765202552) (.fork (leaf 25570508920) (leaf 26912686200))) (.fork (leaf 28523298936) (.fork (leaf 30133911672) (leaf 30670782584)))))) (.fork (.fork (.fork (.fork (leaf 30939218040) (leaf 32281395320)) (.fork (leaf 18322784380) (.fork (leaf 20336050300) (leaf 20872921212)))) (.fork (.fork (leaf 22483533948) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 26107412604))))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (.fork (leaf 28925984892) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 31073468540))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,513829190448619188720340996,37192959956870736809993,29856974738307892275596510602104843,244597423605448176702958263867608043533,244597423605448176703030374238472605710,297767599082865471574570125482344321043,249914984625695158228834904699001540629,337644439144631823594504201035474407448,297767599082865471574570125480465272861,200727545178449032575217684647669960736,3644649027684030516660369002537,305741587804228498985678562294759821354,204715715923834479875035254791665913902,25152079700950013291950002081042479,180786690887054981592196098807461842992,2795589178279578608743152335584827031729545696354209435708,43567507215594198805125342282715198,38944762041267400733681391961641025,252573765135816230549585931142220648514,694494260031045305145744858446818013425355408697495644,30830520495764038548345119040770145,180786690887057399296261342489443831907,2341300876828104719811335405163223560130660,4536095224758256227553485590629,32886730854116157514563312765433374896712696565865,297767599241321796603098800669432221803,29856974738307891843248747082846319,249914984625687904231195323970551976048,25151990491887668129870123727786098,329669314529127012267222960764056244339,40161567950068951842328705229721718,334986226631124635566015799560618381436,11106903696869901902261222961247141354125136009,2177945403340812686520137377560824216293562,3383843584024646028230968598421992704813720744094755854695119237419398,15361086226797692336622533612282886509611551586738934699110869634603408173652472238554,3383843588644862651630618342396496864200873475994859350496298770108903,3383843584024646028230968598421992705949565392460192247562762888417788,125838018288401827792963861511413459654058500475622454476463684428851506517097570209370623]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 993339764805976962727073036816777564463171197095705573780085366695256478047115667946441055599673457038841429265093312179778294835322099660233195483317891032548132018533537689842896741226816315087245029516602293274578536457020349830635430035418892087529049318242947491707297557470957827250676189120660711631055699695629737016129158656545166784325883294110698960659897485225405718875820472778596020547799016750183194312933177041351178949499584110852144198437301482396545155716169161415376980547786587127699528614453149223692469877957004024482723081415544550564051946667390155823227989582444687397811637058994639178141708336815913190458957098707666118235480114903245430534720929823627387791508513702709839912537187699628741063012841875913881544062732036894765932364898067994378140486385511931982179941745413512024231608472419340184944663237572621435088407230018311588177866191441724067573133887186634252797778883803589156778286430083929418566341945421456000087351483322779095111977020706678426308454506954361795666385019782464640228802410024085075276888947714233518365680217585244594898088229156217206243806318317946591522513246893859171641102951413243607196145407010065413432001818929074296733636833871007039003737911262597818894682484182984480711985099149718478708845503697126709245616091527364649761074505822775116143192457564914702270180912655487228399225733325617820327832476403171717594283814005547963893222236718118151890582239761783024094194575992718599570513380235069508055396218643386177132522649550828724522687594591417284631213153884641020833676364245502662867179148319417949288982215916308466201658467277407931532840710876896490540329741810043228889359676540646654052448753973150587002696853742415659264035240430008566546053521032191096897636221199948631973574678140255805912186249115970558092793149406987760238481335195850248416729641344151039324420296237049813519677447482990273008379027975212212442784344912706034381172333071370141929814083992767394771928783795972545062839418450538488381141368949258924690921335648415737015846264604006878187504022966524983512542763465615033196110614259261702520223602872507779485423218646867565390323013592573311883172119728955498019712450708180490456397176022646209976849425824139574867771675326607142109096030712335540403181770354845108413808856841201903623915328802947994693120979139703451221950239728016018455009205480052426586016894625134086103588026594542812051828304262838670424781701566955114170871123774184048900257010681869537881120837236038575590883382400075365007615157354612780834616661243464391358320392660463580793026401525270607790861036010927146647970842892465700324826485995697013070366658320613860408219791200613094513519009370764457850396390396704563168257219810239632576685467611753693880769080105030872356645133794757795365725688391912132725256801384038963845585962939137723584402639825242042195395280928631194417921913150523563040118943598102172264154651975507641113376301140335300958318079647078)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [22068687851214777970012097658524190,40891873363221060489675871935042080,204715716399240931661029344854877540898,43567269502090665129625028923593253,297767599082865470393924452771432501798,4753999269073820604872522732071,281811994949073091083036218040371122728,34400878286054996355003299541553707,271180767299607057586199107654264820270,140940972592,145237709361,3644650234838908657026756776500,19982861662626053416401790695795479808386798134,281815159004971260743622292214492959289,3644650234838908665822849798714,24989711405599679413259709092336189,147387617854,42269670743487100654289191162679874,29856974738307892383682901658997315,146314007111,139865002568,149533528649,310727143239329597863498315,3347527697054309484932488565325,146311647824,27304225998921011302995,3644632100508856551023087981140,1287211731688800043706501192404475069912759643485246038,3288099320137791868688260272727,3288099321908733349556975440472,3723878398533872701730916635229,30506011848043778176203174583112287,2991094064391856910206391095905,3268289863133344097525284803170,26854801702185222375792807223038564,232140322929415510847558245,34388352219162156208743,304676610768885474111001192,265862476112590165051119559366939251306,265862232723678548598829126245079847532,26936109646286007343011323707789936,43162096766047774152942870219264625,43242750948432238402841872903017079,40242836255903469238386607994999418,271180037251692689122488069898568995453,271179793743935201531046476141237637758,30830530399284353119650688324735615,3723878398533908730527130325640,265862476172014914599720371986606068361,265862395022569459364472591800288678545,265862475835286759219624245176182510227,265862232723678548598829143839681811093,32454242362093741088905258800255640,4575694797429831507103958143643,38944454997077333360948870497735326,8378060198302467063055217406730571387694962595163010015030936578900843958330534690441372686881440,4912455596463784758257670165154,2911758289621937579575088452259,36348583891762914624395108503524004,297766625527204496884829701561064100517,1022703971083973888449474400759014288835185777198261368888381143954882896390693089101485445799,180786691213871151963536491380830638765,289791500822561956476607493682885169838,38944762046103104066176506045403824,337644439194159096572332202881644892849,311059148824479106845913790120268010162,34887794776707811614253449079100084,4952060006904763897976056320697,42594189297145527381072347183256251,35374632025900666463176820036080317,4575714140242945341170752361153,4912455596463820795857493037764,244587769029903480873579303445681705671,29856974723800339286011030179058378,4127983483030738796975748741162816463275189806989220544476617466070491894587331275,44542568424457712653901311507501774,200727545010123037155373195676716569295,206045106198739534249954757431967027921,40242836246231324181125711494943446,23447356888771741744569669006987993,41945152189828673927506035142103770,566724052840112661798695573385947051093142263455072814466832041482052358674323925222564208472004603679453,30830530399281991810323858977592034,30830976061325863755319076650914533,999813279286761791826310117152228161210990778504024809,2693952182760441666778899550956,3268289863133308068728265839341,30506011848044368562085525836174062,4068697933341232904918880396838368254454315574840412575688415183058440372211684081,30830530399284353119650679734309619,30506011848043777671793419247850228,24502874146735860711267074377716470,204715715824799277322554708348766393079,1022706458125114753937677199735368020340000492632739256168280375715412447758591618011070927611,1481023850745307100354381416260042962178815,30831451429092023611769017012228864,26936099741556029352577140663915268,265862475865002157194043504385235358472,380176407275923842260080016913644009504578146004177673,180786690887057403723516010550748517134,4039055158496803484834278165038963486054571929887283452929863171711322377000588048,206045106109543777467506061348937241362,34401264537855543892709526683783957,42837340469862738669863241236419354,5268800961895575607762986799900,5189572799381311270169442849565,43486615319706200879726026239841055,4061287239630368194355603794160631564362399766943086441225439027840841697891455779,4090930014475121140384037966322855668772836883017490425619540169346867459079279396,45110475893359959425771834543510311,45434994447018386152554990564086568,138791064361,138791326506,138792375083,138790802220,138791850797,138791981870,138792112943,138792244016,138793685809,41944676733798531495709248820712242,41944914447302065171209562179834675,5120248157181329974775091893044,139867362101,139865527095,145237447481,145236661050,145237840699,145238233916,145238627133,145238758206,145239282495,145239806784,4009412383651727012862012052513920045633441342691604606900212900046388849836036929,4009412383652050538805843992876739381644134813812879468535762030205296615812764482,146312434500,140939334469,42593713841115384949275560861864775,142013010760,142013207369,142014452554,42918232394773811676058716882441035,143085048652,143084786509,143085572942,143086752591,143086949200,143087014737,143087407954,43242988661935772078342186262139731,144159970132,144158790485,144159314775,144159511384,147385979738,147384472411,147385389916,147386438493,147384996702,147386045279,147385914208,147387487073,147384341347,147387093860,148458672997,148457952102,148461097831,148458738536,148459787113,148459918186,4098340708185985850947314569000592358864752690914816560082516324564466133399507820,44867086978116139380684467528078189,149531956078,149531693935,149534315376,150607008625,150605435762,150606222195,4157626257875491743004182913325040567685626923063624528870718607576517655775155060,4157626257875815268948014853687859903696320394184899390506267737735425421751882613,42269848960903835281478738002482038,43567923175537542188611362084787063,132933509403897990269499990891456271224,41864438482336106327835994766054265,42513475589652959781402306807206778,42837994143311386508185462827783035,42270086674409139736314939791774588,41863963074673623860926996015354749,8762595218031459531729811590747006,42269611266746657269405941041075071,43567685481380364176538565123380096,132931562292566370073920231939003257729,42270799756893072633023721590887298,42595338120010274713030112283136899,44217594224227918884573400583508868,44542112777886345611356556604085125,44866631331544772338139712624661382,167498630502384936122017563281205629831,44461220852975272587126889360790408,19148456740462739700920832449975177,162185288936490540856786329507153974154,304677643984516255468393355,23366871025121762210432779341534092,40242836246231619887554211526120333,2994147345219181250909552180605290157557209261076830193466318290051672610543244174,367305753496287192855106231497171700502821642274599646586544711652355066827663,3216468158432305622807746840857034243385245432424101062630539476598927443587502992,26936753373896771997326899487871889,37159692081219635016118158491751314,37159692081219339868212979138925459,32291636424574613711617968346076052,2614616411533125878225601500053,2614616411533125878225601434518,2614616411533125862831633339287,2852329916837526664636671988632,4417277155666058993050818909081,3723878398533908730527935632282,3723878398533908756916214698907,5070913132336882697309108835228,3723869935610413541557664486301,3763492480381300689683561190302,3723878398533908756920510714783,3644650234838872628229737812896,4417277155518394959670354580385,2674044787859293618926168249250,4753961791930654664802058638243,4753999269073784576075503768484,4912455596463784758257938600869,29856974740725743914825768683082662,3307908780684068547398021354407,3307908780684086572792720855976,3406927058127680724413459469225,216680227991626147811965585191812043690,4991683760158784831759117456299,4991683760158820860556136420268,3723878398533908756920509666221,216680227991626146631373964474400740270,3347527697054273456135469601711,41216362200272439403626001102967728,5031297842006212819711761978289,4991675297235325671585865274290,4991683760158820886948710454195,3565412399737351657696087249844,4575694797429831507103957062581,4575714142308998702820923478966,215350837706835706419815510222974325687,215350837716757361802056456785755214776,215350837716757361801984392577199215545,3288099321908733349558586053562,3288099321908679299764377228219,4555885338949590164649665762236,4555904681762703998716461061053,4555904683533645479585176228798,4753999269073820613670764811199,4753999269073820613670763238336,4575714142308998702820921643969,4575714142308998702819847902146,4575714142308980677426222142403,4753999269073820613668615754692,4912455596463820795851050587077,4912437462133768681051288769478,4892646137688395506226247963591,4952064843050818288247933375432,4833217762395335503453115126729,280485769175771770241790212776003834826,4971874301383395579727426819019,3446574990340905884941785371596,4892646137836059539611007259597,4734189810298395324043813131214,3644650234838908665829293298639,3644650234838908665829292250064,3307908780684086572791647114193,3307908780684086572792722691026,4555904683533645479586786841555,4555904683533645479586788676564,4496476307207549781085215986645,4476666848432160529054062220246,3644649025913053013600563106775,26936159182022499016046890506032088,281816538773338265745710202053815702489,305740695368295163999969028906449015770,4555904684271605314527447880667,40242836246231324739633639013782492,4753981135186490356633856152541,26936278003712760627722096963097566,30506011848043778176238358955201503,40891843652658051479112226904380384,40891873368057206489992163032306657,29856964829951874786206165306414050,30506011840789484866328297576567779,244597423605431251003163463579737822180,1022703970355473050245439786965695774624978263048940115533228715919433356732888201553387131877,181245115454917082018488752111769658049384592708582,175400714450346771851381695739424308123924785664999,1022708447418238271447533764343061445875350825123136190865771291442910192314377436988244759529,30506011848043777960030392737829866,30506011848044368562144912617509868,2896650335649181557428597256690425469670389,30506011848043778176203183173145590,29856964820279139505146324918506488,38944454997077481061004461380473849,303082807254490927556011996220332708858,38944771949623418457329287430149115,12163153856342387330883731875086823016473211476660699272188,265862394982955378107340423002442961917,303082807254493345407687254291807212542,303081509170366728758077727072353260543]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1369714836002699407642217290978186747159293409858960894693073509998017578112312506020834803469795581314008235566415548779552916889414918965124238582484935050070095071349396117724732489074297119982365418295944172267826032607449826560742576855845245635347576928846182698789769015190235136944984364261298927707237015177365968696773913021873537968513954140122873518438313400048457799180778509141283929600096648695977779988369072222652307145143760012003207355039888461551318075945388512844478101765847551374104415355906372887572872888911856166665960077709446208752168153460827894106040437913783365587756080196056126974769699083078909239740160352842825112798631013886430226898604723901669992106676016779467447672735685875742332574514810451656566982237456582584563251196482416573297767300341028293144437234912655299733658975240434113595938278064785391705389452862008367358932748518497472831697962484309719787446130329483260759224617988074684071075929041133494590136051155100026319984565021362210758972463380952782353557313234412056312037824731722113931469227198417976166010471120397660730847761846917121703345537830473119704766241019719263881027579212167171282880047438120737944449389588073947315252374898194110675635352776432488709774268252720801936263239642694933323875718043238805709863657992075242411650783145835388359997708337298884252560762431007304243661244806762577975897114681269476838336557976385064188473013675067349366623802247747154209741101816777040821817320249691402998078129803607032692336325059450538597232796045584336515609472197317037789113614655179380699814498761214631860572761113582048900889139547974319877329031552082131294239316251582721287172338690935401379255827676670474842956177832734999465191946863851561628050594205972720404243656836428429460604134068253001248904741852339218643978263023855156206641153062404883069473902563985931723363275955616971355617082320191666319609033665309320544570640096355586464966778296943676098719388478376012331527446613176909642993371943991463229791889690058951528759466008250392160089716502412078996153255854560435138934661695083731677893628833407874307997223890991741990045268333323296487773353700935001665019653724696287849999462496207313718799243522307005342518233551143534092893005499947663508705221944283993907636742699435027691257676670790719696475595764157096797686300152861850101289682130041610312732201866658349946785950700100437573106695952566241628909424014355892944375150641305373634554016937705971068903543829843869287087262395610106067949741603442396892034185786685313881459924772613862219899608924657431094705655598659071643119412643772861471921125314650849215269479210950372972435250668252711743663727579514858800738625402262276561070406645971950252112391025472384048929570921717747759964086144780635538849001594125896983771207768153753575423744710543849119203124491842071622841042374622644203621334785246673982712353457193715311816143238148258411097482947164616170799019819719586733097924396465895014621321626109302833509822663037132348521699494769031415141930356684374220496845006465951588293807022540324533508202448890270107089943133792681318277579045936028466037535964660536440671397029196158220371700665393425191469073649211587045737364428234171971729480622052604943367813139402370731729605722178164505080784014328936543882585771398296099077383099768851961352823743475920747311858741123501726628794695210979981565954678968404139572384793619573438267036058859664350399415599463481688149052525252566683402101654246387192861041230101950571558117205949443665306218713217356201811108627412890318633191382937970909589440755349965152905012369440155109431039783724741393155023022691861018336607069608212257457865280983550271557108477750801724557627733227342807903360844994227547596615409251774317356330038811184706072493893899451691847925146098270489684036646870456165045298769740143433231311568480361623018200907837008352857029526649916631468580691271512256463799116441897906076886763102703860376315937528486139287560531191684486847550046243704034564628059730292640891718692266344722406562563689097758344356774649898731619465801079561169150360428736603065027897375207834414411057078007567016843666577431921094288153120092180414914177014662782602847838299583056317510948036497061200536113436930098660219157052537718775232561482875988360469757753404462953768821310555178856)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [22068687928581750510445708561355780,29856974740727514964384231824331785,252563705030931376126233574522846286859,4753961791635434684423594808332,4753961791044994653306248664077,4009412383651821392423209671008134510712673548911781982015704158697882517144605711,1436854154298139629546716322587525752193271838808151057,18057492944369093040353259942471787955307692720515583836192114208613809072370644700742521302815765,33270065067051976342535730965759488176338135472171727119199829485447841221633167856663,7602057936872654852432700430013319804888357645171176870939,1269208223501768491333106138147081488740622198088406044,36347989616469660892570702428738589,49477433819477179411165545513860360103719443373741935590253605461943391264,265862395022569459364706811967606887459,37321812696675042520708286523020325,303081428020921273522829946884962128934,36997413005813602061590891610772520,30830530399283615249872336041448490,37484250257423127868046414793085995,265863855375867962913309200399693517868,37321812696675042628810070742701102,96427563187681249660379117067344543429179911622976408907060275,372203474579307724337596985681841820725,38944762012251852933385782236812345,253903155390880393487528392234463106106,10986125392613375762481839445478491177377764888587490825276,2874788520043643710325391624171279861748797,30506011845625926573037897893188670,4061289051752983367499366850269412098371007131213615904287611843316885761270486079,1017796326450756385323303527610906519970856638473638978,4282233127266247505560042566729314347337978947,40242836246231324721562065900442694,33330773469932153114460799101604517638418823460560643072946051348449104128729909826631,4061289051753226071194048941554599745550588427626348332914113468178830364358480969,37159692087263968966286125012456522,37484091789007808107531414598554700,3288235946907562943266064569421,3763604910925408855148904453198,3644650234838800511252675728467,124841914813896800403161435276916185226927593633730808599260947109290231085684347618202714,124842096939100922111532861295821291545410216385832428731479538051197808564281203370497115,1022705463478775346755499740648172466075176508906088596454576225820495511419315970697082442845,372204367015233805325378681560091399263,38944762046106646003185838929744992,10544838505996790878585371873455051089480949450164382471265,281815159004980933183323050757386933346,8141604095638547892120304075643675190909192072249525736552,3211666673355196804509224523548354820213675114,4157626257875491743004182913325040567685665037347581313740531284748643079401247852,40891873368057206489985562741314669,3288206923538307164594506208366,5665069926916418109239340080740348069509665906,26286993318060046824709804441834611,204715715834672574343773432228915319924,265862475865002155865607695309296112757,8141586134879372922817173994998779313848241154857617167482,36997412994932088985341109347816572,3288099320875715681430851163261,43486476661956663344217073532376190,24989711445502495691966087917868159,32453885830526723783090145503745153,34238985495089327422093531833013379,37159860451945310204367207345001605,4098340708185985850947314569000592358864790805198773344952329001736591557025600647,4090930014475161611569428971098926490697368863184375105802983603204850408205063305,1022706458125262989525678678101845828337432374818936834729870254628389613795352959543231648907,281815159004974888111430989679873496204,38944732330706457938591391767598221,30830530399282434370021244626441359,101248867491562818833801255342198914292288746921722165474497681,32453905642403350847595833979311250,372203474559489802933572223882201470100,4991680133381362016668612301974,4728248039213607473803321072649480717419746455,37322139518890485843187749662102681,27748455804794756830026510030836891,281815159173344405303593612030386640028,8478221263724764295835003186595390881919813847261591408643101777128198161223296156153829574055070,303082807254484882779267842521732224160,29856974740725743986881163159966883,4575714142308980684023291909287,353595011675925481313622101479824364712,37321971167507623768772758745552041,882052314252975424582828020148779294509646996584400318874365531309,29856826164950110480508988338771120,150115300918572582566150662162123501840550078806544686360347280191158119510138851301061070815224927409,10074067360963493659926700934141623119044393853440427930911117937351554134480369658972352926684739039753671859,297767842749079284194486322639906280629,297767842749079285079930038177964758199,30506011845625926573037906215736505,37484250253796350409202527539336378,4555925234239507208155616023742,26449272401930183902095359579624640,3723878398533350242383841367234,2439314162932590049890596039126923661972676,41216391921714895220887385137386694,134470283546630348015702813886870229444198434116810,2308629781919647840567095672794138992186571,297767842709465202494686367860962366669,22068687851214777970012093631698126,40242836246230734317731287641003216,38944762012251852897356984680977617,2814900155290158374912647394560452309619922,3049094187148236516265884678856758157972691,253903155380974455616898176337311634644,30830520495764334128664042811561173,40242806545342526317200218160272599,40242836260739172444787531461334232,11330096293040006539402480719477573655202960601,38944762012252443247225932884710618,36348613544293647046386061483709663,265862476172014912385984982352971142369,19148842992262549350840910433326307,496667228191068469838730517192183624811317819437765307630426013050059669902565,446096283949101959950210280,4009548080377846352216739420251652879216548285949987362597626825223715306094204137,138253991962742876746046859520825103595,1022708447539706962923459920073876845052560437818453433313776965495455103607066966766493373676,2337505251030925999026462627057,68632501707734336259506950241711387149152703568948996438320483916824929758850955243666868077296096498,2814900155290158316873581431276759979201779,343615741612568149783125404800753407220,54886070793262788750964941959209771134528833724524456627916804867323335927,180786690877151461277913056608269047033,269408099157023010857464874322448136472502234062623996,3644641772358171363418626856190,29857420391886331842123347839522048,297767842154864437379381268491500786945,303083537579696609788990885333387449602,297762730957922875883280852911151650052,18324491323859206845144844423790948834749002939202345344443314974105520866763101736347958420706570,561516319727408491896345337751103691484632706099325944863694293948831795529294544147417905871800427758845420650108173,4157626257875586122565380531819255032764859129283801903986209866228011323083724047,18324491323859206800658971139929533005455825136177790809105149976376260188299493268277068672800020,271179793743946081863423007803809994005,204715715923878005484186006542571312406,303083537411327093925120062428417365273,200727545634048443732645679314963469595,10073614885773089423833413984255873004832650376450491624760456346378217532699829678157803354570458804394399009,297767842154853557047076794422966359330,993845963730354090201080174089524756296421469681980707,265862394982954168886535065768265520420,303083537579696611560004540344373089581,40242687689799242252957645939316015,281815159173355285635898075109173499185,30506011845625926572996116450415923,949720403752561999579436980494056660324035161871680762220662824281355883290147807250085362208295510873400,29856974738307892383735677410907450,1644360053834293268931615558167771929417020,22068687852419423748623281525495102,271180037132861326126063841157587932480,354244615769565360657607717522465985858,297767842154853557047076814216054707524,2308629782974481707271758689410057663419717,281811264703101614960239757234191734086,1022703970719723467538426555412386776228941937299729179553256237329468992034087230623324575048,30830530399283615249872344632399177,29856964832369726425382651124258123,29856964829951874786206165037913422,353584464694173729691511836379152717136,3763488853013491957046961411409,265862475865004573717246933364547753299,3723878398533908730527935534422,3644650234838872628229469377880,289791500624483086086589599843102627162,30506011848043778176200975827375451,353584951580955029456525739244800513373,22068856289649154070303106226591073,206045106139284562441307294615890335075,252563705030939839788697532302248220004,289792230989307687936742755783931467109,522137911852008663618344802957123603595361299695635044254266319547040970148283319989659541145834354608398895927793000,40242836246231619959664587495085417,24503042582760059558288850816505194,30506011848044368562078928765490540,350936555684355638941192705867319154030,281815159173344405303521543444453660015,26936099727048771907200412662764913,29856974740725743986942745207379314,180789044280397931634582743388680099190,29856964829951874786153388748281207,40891873363220765341737700790408569,507522736557066863159690297036748116172561880500169110509125161550801525806459,279024077849021697082368180515200736132949328682354685138227526849770141689727791427491197,10986197228343682724466546440596937436988037650616274916736,3723877190198438993646545802625,29856826167367962137818615895332227,1022713918095307457910769896153449742265455376665136559326128443071638029962443199003428656518,30830520495764333570149508827223431,2308629782568744379888528384419723834824072,2308629782568744379888528690664498496017802,8444846463801155415157907804313819245257762758722486867448113619524713180859168841508727190459787,281816538684202956582497904731738084748,455767690506018993347859855,5810281573614446138144057087620345686018030450367101482278557326775699,384493641742418405522146125465017214078459862931286249312422262449328239154581,2308629783948037364619671061099467362276758,36348583901434320983144962203850136,297767842154862019085020181464122135963,1687921509249808533213330817467124326012317,2308629782568754283408842757536114598483358,29857420400348812579478538015905183,30506011848043777960030392468411808,38944762046103104012124512275961249,28315135193648142646317009315632546,38944762012252738467188707616101795,40242836246231324739686423089124772,40242836255903469238423998906766757,3723877190198438969444136555942,1137511577891686624730932940520992638815472457087587751,303082807254490927555939795688977864105,38944762012252443247195142530569643,1484768762309598666152902183735459308652859624858588591,38944762012252443193167342312887728,281815159173355286373839906644562286001,285803330275256584802972368088396666290,26449272401929003310474641363015091,297766625527204496884829701559185053113,281815889340101017096033337210219795898,4061289051753118231407380338995421077490240349103653784336423305888905949917484476,25151990531790484444603100012156349,204715715923878001056967428852278760895,219332924006678526883104638174404875712,269412849394183482057630422354510742272736904391792066,297767842154864438560044946779058640324,289791500822568000662839593871653606853,124841793256283331328789036494835909988400666876091322696927333486258954679307641791190470,30505942510102213065038216379012552,249905005610828589575067463879359108554,204715715923878001794837172006498735563,2901971893439053865579837921443282954589647,253903155390880393487528392241174222290,4991683760158820860555331114452,281812643986184034713948628240204830168,281812644075325390720066467934923658715,2308629781919647840565619933301245562066396,1478787559276519576472679436175409020180375385850451422,4753990806593047240681904969184,40891804034950016888066559675471329,27720473652937132818245685671652573535199961002241855870229214496627627519]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 39765301905102731241229210251863962296939565330881306239805055685114201045785343476574286791377239382004882196642890410844894272260439933112224854641284258039362588077277037246549662475079040682159020267789125392584412610983615133775235130783152603760419798746971246782212751387330404268080492479716870406437112208782890026462688067500605254742679460283080295666136061100506953249941332349966865205292281792879692060296868699320311974787089866498464164756728984015421187926650325556007805393801309291036128212325365725406017427614316743391340487808965899830114630242714176294273354032645157818145857721809795675804888299547463634590223778121309012494409893118190068811665555504603172329671303796013968459810841282185259401120428965206028269570185024335480745204785541518214242528612763301299053001639915650861921910147082686758198199690358486940409869481201605586802329339946231563958836274702321713969334698194154000458981487226546339298496050558927580858280934247412485449447111590560192624135367928478953102867836340456519823238415211195394497861975098516773955860218776873354926060215875433843800753650864384974410753055913909468177304358015540060664523641508036569027455082445615606581593507862327335322458147663769587075046685802334293722149522259854600616620709908377255050945067811789827297478757532694938188847241681891728116523952256489870141175967837533147983094672794699358547060774701634469453640389788199049784820054849675923204708169266029740233256735372701218886068840048263310132874301260533249304076430332307032901646869971075547518576794742307973374531702814206737835570105663442049407784258874486860450986137249067852039090791563126046258374356556238836936481347637912090764552592757708584488884871762650572344638177494215068625800967728789341656727590608304059531933761291986525787493090228032758556789162759331201136720228312640529352522187181094741132422872366237885333823911560311470314355304763270668017825087380434852634140769758862331037745312377177908129694882624025553657796795444249510752821700912911738341564882953129947828355952931740030185551525368834162979058394160638331253931001285797455470224249692500713442707392618814658330359028432769489962396277821410141977004894712228068538672994799995372024434384617330051035496919828441235625924697662881052797689010862839611825299698605448550968607794166707159729844965939247683874012273485050624184789244678305351994840120004054587782393674127520282849334088869721808660980445052769390958297022919694618565876497627762461222297822615716782296690186131967561549053228692204044788547101114137865563614569083018201480143761544935548113324970351432187621548566188856683225675742010845606038318715307251413067333422599906140134786518260883739575777449112063168136926496026786662290273893389059300940059156179316469375953557152753408588746339379151522983685352081040828451949472379916088840972470728631072601456694889216875348951715402612919612035816514888783241722500902232007194196356344455376681387394362381764018438050009714888208413970296350232106566122763171182219552053997864049668331685055180480245746249084783777185790944669270661675434150388033633044385576068356598057619618795030511249459801519361749541457014324091995745515923946183305719306962665936339915319380852197357275499513012166287842542289919773260154304349002575631756583935863347539099203210354373384345385994775182369567603907510744524546591141306418235074154869251528892490998787478712232100801842712995679952941622701552972612192603072683834963148387748571631216780164804914617685093302375762213250284767405211103133917802337226944919963346300311357860373591313696832595954853921220762687171895241336247271398365512739985079827412139595941759531803345328826119500732938755960405319681254002713648929383795483619156558343347382012094634541926778223960873794983686968288567359537741290619734752775930)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [281815158975264327168581900466495165953,289792230989302851790598324310127547908,204715715834702797636819731746839631365,271180036964461581656105927390750479879,27748455833809861944499745350948361,281811021314183953288591506789509633546,7780461189925799721752277436236927392990908356653629407012260714390881508516287526468136658939048399246988815,34401264523347253393620483181909521,281815158975264327168581929058360890901,40242836246231324739686415571916311,271180036964461581656322212317681587738,329669314529129429085700331937922979355,271180767418438420582623331999615292956,1022712426975604820747715539847288058011708032438852942178585606380271270462959979919777732125,265862394982954168886372903193915430430,281816538377193826396929646011731940895,265862394705648344612942549387177367075,8378060198302467063055217406730571387694962604145033791941984409252908663031673225874589078525476,265862475835275876673440246468148991526,33103002145452433817909320525551144,4912451970867007552095396337194,2308629781919687460694900454526919250286128,4753995645838190659735691204145,281815159173344404860799685675424421426,4753999269073820598275452966453,30506011848043777960030401059362358,30505982130228837633523022038734393,297766625527204496884775658363656607291,23366286704125035495188702297232958,271180037271470711399096540311254210112,200727545178482882498184913062997464641,33512898678580192476400663704112428039668436327053244559356306036665204257283818919491,271182714648602611815201425556213864006,22068687892318255800852101250422347,228783928306754341676647492625515205579207194683176878902839947634052472552084520547128909,133426353745,4536115777825355249546074101330,54455112777958980425299,26286983396404664655827450216945240,26286993318060046896774012997834329,23853123972656866553195402505590362,36835133924361464179372770690438747,3288105366537777359709937374814,3644649025912980896623501022816,3644649027684030461684249826915,36347989618887069755918813199603301,36348613544293647046421249882330726,29856974723800044120025480812861034,32453915507237153225034192329905771,5159845313771883211573554452077,5229169955971864506967905408622,5189555874714732338171133433455,5110327712200468000577589483120,5427395123654208079483262867057,5397655544949697129464526444146,5159874335076400882013458011763,5199490834480320189646515672692,5437269626206829298261298419317,5476883707463961467058070394486,5159816296010221388152397010551,5318272621038750063339484911224,124842339787561885122492666024643169562080131569635426212692403978314353879965847403107962,281815159173355285193176217340144260731,36997502125405991713046903845557884,297767842154864436936659410722471548541,2693952182761000181303219721854,29856974740725743968868964479964799,29856964829951874786153388479780480,4991683760158784763576779052673,281815889340101016653311479441190557314,4912447133983047440458673821316,3723877190198438934259764467333,3723877190198438927662693783174,34400957528725801118401359754040967,3723869935315211555790528485000,265863855375866753692341680591165986441,20446610168748161147707222080231050,16226640818596233474598515771610763,19798008903380192975681924988671628,1022706458246761320158388455958859816481327165138322949468958835563991059654884454178485442189,124842096953950354255764636842882448869264475578723242939431899087661647383449984717559438,265862475855098635551324661907005347471,30505982130228099313362727255840401,204715715923878000761675388690687989394,16414829489969284127477428128339126327112668820,1341088528850547207576482719795803471126791082954987157,34059274326232235783613251122833026912490889322307626452595134586858549667602552329878,1484759992229295328476936901707767183290829680346142360,1341079759840499971006083886958106937775303147144091289,2204283806685680302777497551571262977221838719186466492373620970053246120074598842689435997850,1287211731689061386545984753071077159515751818330379931,993848156205877428237179536917616913653569662451259036,8478221263724764310666343700361297928598162722997501404223808112392698635721101267280594491152030,2236790344233621635742678115946116919763272435545250965842719388620198412376884287892870141599,32887310717063413337113088666322112093838343509665,18724284065714704330849871801424319965357202915790650121210646811386679017684604446349902962235043,122047519106602082881585457265569086092315010897573,107672401642208914133645998553317784974322143137744179550033575,5729401733612994218760056042359286793997119017099479764835246496028329,55635704398676391728810,27422946905149825990960749471700651,26773830569670458164952863059580589,8762981469831269181649889574098606,43162017529416284924488251405866671,41945072953197184699051416328705712,3644641772358171295239509677745,1860289496390473828880761493148673475700047636612389552711806731990086715576686258,4753995642296199598409037420211,5665069926916418109239340080740348067630388916,4728297049179121278206568344148675895746467509,993845969037969559076463646693601009167681156938831542,18324491323859206845146657098451469908422134803479456065258167761441913855347204632273157780412087,1796775313462710492229787414868481536005816,150108459076946522686615265363187890784309870592974157678886815098762001841027986561655528562546185914,127165450817792380289678137366088204971610818877117,38944762041267400859782167568881343,21905774932368840270103697900541635,122688411335,297767842471780716280275107762575251146,2700651024622558960846742299249443842987724,18323786508416323510857010032289687673934879342654409088177977542772766504181204051459046267688667,37402674907395443577681513712719582,229281251506110659762767302902889963498512270871149138066240978869670897513663274436269804,2439272291520476847518667028857126257071856,2285823443060414199377031206139410585637396687927456164924244410904664333364072471349171590897,200727545010089186199406317931283912434,40242836246231324613532849448195840,244591987919674398055284643804702349058,27720662375859030592051698736208966427958611974529057174759637058791413507,2221506864029813853147691788967612498319108,303084186547469613035870263197219165958,180786690887057399443330880924664698631,6214680774024494630000785919697981925394788894711434491874330040080136,81344894730,1211813463683146941646261969319742419894313556852619193805523995376130395794559703999445524282244976088845,227086120164875803195390418005215671343271899992541178562554204141520485095182,27720473652932713248186482774247054216910532030025203149526105705069942543,40891873368057206489985558176896784,40242806545342526425350395924059921,147926181205129657550691637878677795036261417702004993769189858600717180036344605191774064163928151828,238730696688144792444168740829020494663256046910590683475637146816491222295987881296271125,227086120164869222382462746089905175009948174056130819298495514462981467674390,27720473652938137497802348694533891533777408310537689377697892111276578583,27720473652940548199107881026197865281718549267300835936986477759781148440,27720473652940547291843580973375522715321125716399482751248038946380453657,27941653058689664680687728105127927145393044860219985502185154811255854874,27720473652940548051988309103072534879317234660871154309587522030155339547,27720473652938136884777192487872995897035838026759062254064105253399435036,27720662392314478292093682366995091483792041265486197388241096669488486173,27941653075145112086490567889663391396423844938317762460868702962701309726,27720473652938137350682776771408561131376093704108007750298936381650769695,227086120164869221176793307311378932788242264544581518461347034294758589863712,27927725615241246151418374420500454336277066653927138453855142222070269450419417913121,227086120164888967633583498718300479982222881881871691080030021226125482792738,37159692092101738279995128829876003,227087003615387886314744356687304749506614103184664935198241084676909177247524,37192959747954937599781,27720473652932713248186482774247032433522137106823878001936001830783031078,27720473652932713248186483505087119419299079504557085692707960245391202087,228783928306754341676809262179750656878405692410170563600240672348894562033787416926754600,36672854840491326939714692990801705,227086120164856056336865715533546555263792784201985645818083045922093701273386,227086341047738593215270110184576138925296697307725225267852144781759440230187,30841743796680929460415164928383246709844313099300553092985624800849174610430322284332,131250396916510839189747132152670334083832389487147628080121836922586277890220094010284198906633131821,1629753622982402767623085890315774900573532811585484270081810545613668052677215973125057419054,198944534055469087844614976845187365792667579539243681989326466182006493381249711198443311,198944534159220611702915213240519594351966942674089401843091231681869588294804184110733104,238730696702967989117939551843898675215900369838177779697602537318355578854930531847771953,3409146193266753678947357540374778487674309317501390173108925170245312692301862706,27927725623383098349208360698714131175378291703822269016622766753379625686973371651891,198944534055469088507182624491576932065198100162868946190676970214477207123596677605496628,16021777069299688639579170897093699285387250728393914162302796427223053759174937255659911282693941,27927725615241246151418373215125281641457380445319434330942355701852725331640227993398,27927740458339906183179366566999937093136111123938705616609179692006573843431986304823,29141908515983416294197793259056307711024234646862212447131289528591310819348576474936,228784049834720511452605382439212084461864040762489875669075316734255283984995134966339385,24285221442318003887282101062972412611400825851390904449439256553273332678004834834234,33512898680390217243755595618023216634264900713199746637210049776225209511848250185531,198944534055469088507182624491576932065198100162868942867282422527627737043272173334566716,30113265194176531038237818843737780840324011528579898590247532279017574845248238262077,246687564854570081006103016136377914102251690632697556172649967658229170925541439537682238,1860297638242954732867060135907667940211890063407390231097792402463350737129969471,1857901653181834748014903660681643655543795611453025040276552675750518177652248729232740718400,1022705463600288498774858670213003112723948026681071978848926028533748596078994721224940328769,37159692092102476149758077211940674,229778574794395302383523457990620508936177786639330674428704139145072898126642268396066627,124843007579993585397550453340290136171865536155665073451538574739405903405478747290474308,238730696702967989117939551840081976669451473231052918550870137466506001183297506420987717,228783928306754341676809262179549789622873318625727813686400041776373731496239856841135942,226794635457458736703043911888088713813661173920329420280107239526948239709035290160273223,8544970855612989118920454973777597806694699737701860815976301720288101085238313473416721051686728,16054300276285276017784391226884654448496620526164303364776903198494005979240746284188406415365961,1629753623832335251070281467312840343814463134422725235883711531918918131861079250220661086026,3764861303305710094182687692320049769882429188071155177994744190867305746853533515,238730393072003543075804178010610468909844458846869428874606049124522132100169076969838412,33330773471744054873750847173655573432458404358827712692425937759538098284492032841549,226794635331472420263380855746059529805618639143814755788647450008131794655184754597697358,41216362190599409317013713315338063,40242766921589124758391021220960081,226794635331472420263340427345193306860966055059296740028718465146594869354190689935824722,29141930749874022109123477436219923932050883899721090196007328369933730289568271570771,2482843722555667435134981601133584575633236,11182440457154461119136981285411326733108397118503178573657,303082807343622610384487175481714808666,297767842471780714951839303084682516315,24989711416489013764852949767591773,2052702877929124645903210152585007542146912,281815159004974887521045105129060308834,30506001937268728167679700815877987,229281251476466071138818287655311052218727197579094853803905766887071900720589307645269877,1481004571746467187767210688394810408146806,281811021304280432974074240026029594487,36997413005813602061590875504646023,68034781072853395576712,306417559575062459265141446677830047625,1878330697694122937239346470619892818935729388605392945088876769818353933646680095606446331901,1158074080406959851024577942666794430802619930420991703223646170688666350118557656845342065582752637655039]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 354353810335781511686463369946654425172027886793336410113825996950559232330410774782628725004620660488616855571719618404538594889808912560845416073672891750942469168538536183350173041306228095165963714272741458455840029413601372941028481977301747669573738206303989915695469823903777354369023286498830942784639611086436673968458890962097866310134722439638649968926679953378299090713206319584712336064835028668804314696876374092783732905422531209356167784804040147840962317426969273538913747894929090120860574524873690116591391443537537341435291510072013607405480489614710086857812260404554301053105308843646330668944993800055794544314562533116235161099385928311254746203964386265035648727169200461834017899662576672444406273207385505975477281609881636627137529574075458613349863987030341006981218377210118487980687508187609978286762274482912640453713343300213154163701594224150416398893780741423203262194962981172431315051223786909912423152279738450037645378665636156130366146867613225849568156255272474153766021746655535322411147321048927973718958146791631452022237350814732681992126426238821082813914059244225111571746160031147572313897145370563931071495034053284045958933141922084106201263444575250592866309485856384009194169086627539173335895038697411698669887207397923936423769673281872966513323093712907796885722556800871910714004309797775669934681964568764157129885089307542426782258098754733966585262586470353787842585140345730863816872731089798634452491999646960142736914282960670761823390961223692860989846304664377657551012221866896559226890253573639351696407401913920454889321047021738530613342752440997815238921876362841702346228710752164060044034057451813893112369297600725670780056501967256336832780792865286341019435863511213103779156148398605389961335462073868478163599279581339188757766209787024232106942805637475445822323719296908398908365413049495730450507509277899193815365687401472952153521105072512852947395463484110414616914300600089769337542763748147642579407801795444059311965587519301979604917685065599366773307969449227924287360604188227396790879334549801953564162874586067422756293061215246218280585420339554733409432160931696204965024653725981715042785294146926424942625344861536642705900703927648317944104234494245533063722817291774942683546422082583582646407412470036276634689181360460623698068555036338720639796772676159421010220949765116496621975225036550859673226860422279534123830721398476473040282635479906687276257141317171463129455987064440975203641774419813680638994402550627620855425259878185345075064916319680213171471514909282733713603007066158189197184578333209127473785022783408388723130017528346155599013135131824850769358245781770205646717119022645008356555712377869881193860430006579111059223726910881056382052776247250317631279111800106847638847938194953352625758610280698557359375396625073187320945386184674009977323450810794550664909689599950974420071418438955595859784185539598430754392987812633789668045004603878529737014477795433594629818942260294413663004843777990833317289808585397193126747797681641063983915228427995660995587520915878042202996639386744349796388414679763379414825638003017028260616726220358386777414981967000965812883745327592662071984248338002280752613843208092987327325409318477755351524144632607411324983828929725052371233513036437746731399715875218088942227455308117435681227233636723280816338706812128450085510923029405976716874709171999118321050891018204316024922222550460797112325688345594091822664389671726069242842530425959427623683932839589081681034418476461540357296708561983816117150685588301589905544023832932411522611231544451913712186617820425982989766252138220192512188823389085921554383371239068760980805960021425399822722615767447338190270921314411221974656742001332450811924156951652924546856697947843642813994127018291831089588191899673525252446631597926799129975479179049987324255787900185189869334067262573085460391534170)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3288119873500074831258585700498,36997412991305459100454209546623151,253903155390880393487528392232583796935,66696020751470984332238641286424865389959195665997090630244563,18323786497475212257955085694184310558017694421485008159272736165316951972356980067496829650213076,66695873625911654418888689622202990672461813574210745392011477,30830530399284353119635293014464726,32845106246875499990847836326857454967905112266295028952459621658787861283567897417943,4912451969686127687807693789401,36997412993723310739679069849524443,9927283402240197948970103553388830075534262748949753457356500642487784387075849680739555618088514649498851549,1857901652635422066797505636694920867846231835233351759131069654522024097780019946643239737596,30506011848043777960028193713592573,29856905399157844156814854253353216,27684892008236379426677296853374598030526493728523406099673452744183405536954874599698,219332924006678525850086970036200773915,36348583872420101312393860131854621,1229767790437814780719606255772493662155522762061629224403253347025519038842578054669214871943746937952542,8477792276934673002416682697224900115982848924875784660101604885727075077693826198461133046913748808456477019,40242806535669791468611287131789756,29856905399157844138796057965861310,1906790516795950567452707230152959475863656516401162758568208177820489188210685220860948912576,271180036964486970131641859677476362689,2069001871613459173593639282693170227157442,99061635528,245256683492843125474923215834355014089,10074067313663562525713196090688158211217862084061108947566260985843586198822311567308753949026092682937899466,246687868470694142265244211973122596416328872148798476101524242467097648801085535015934411,43243523518530599723453031593023948,1629753622982402767623085890315774900573532811585484302752241164571447394631258611079076649422,1857901652635422066797616051156496183291510893993640648029822763442791528567520113539295746511,1857901652635422066797616051156496183291510893993640648028493535447006612694616306479015401936,38944762012252738449176508129876433,27988456271915671404831090594252287366078479929802559789153124015695131868551616502249,297767842471780715985055144992405723626,42269215117469833962630544577698283,32845106246875499990847836326857439999570628847870839642354796354776796441820240550380,150883037255315317555635079811276478959,138253991913213185178547718289151760881,1030865046122211322512475293502413052978210559023907172346765128474036946208693658830303926770,1050906940580269483105255019205717895158264,69453588510943375259495464946949339193641553435553486675009171212177288257353925816268147127331428857,568963797382029457682686349175487198664069750106807919613794703532878998106057666254502770331886620350970,568963797382029457683414894479661868378082787633604872462224467433819692563705588499216692727851283225083,8478221253777267480319780225769524147698882289015790157224790991932645668391587060611049372883452,69453588547611017783568101045719971188649423999683900542691691432041308644260426887705203417228089853,72155595394727085623287326852457973644801966470737101149888757419534555644518921414540619761317337661244495206910,69453588510943375259495459518422160603604349811470871736188463739472232850569403172515694043337955839]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 54732950726780426594609741876659337481177029377253811491823121473135759956784238136453814586160247179322341201574792973103575161673869856576726551832327362236787136940745081404864682033778486269248245368672317197093523968610964632922117310166745159461310263982101983962287967992862718489538950935219134758949220792732248966804456147004187451023881117581944971179748733173987204940180711697059444825084023838386888717999351827107441883597680853672093260200540839401804082257060850973837529727318528221740140521571944111962642200811325006012490621952626429710725724839624025311399290876523664441392115365546123626722697791675320945359008160004887684414847036025517841458282464751577963177603916933318545738895555027354566999487364484749578721917203829354869004738953934047315156732579896430883513906426795106619611990683727059539152921094881816288713993604222958014326775746925928819123773849438689350713402177842921560253775328652887373699741184940790545853052745909069394336121808360533561913548195989068722846360607019444401072045188348858818168233047467187129202949295566282627345422572970940198266293333783850336804069511735354609731584447892609370184799057046367754961771155772174737563735984236998985957640053835003918600088184085828766740384816399187327836227731839836585195322959130907317540751369676588487551157989872520683126754184702472463599887910206978463374150342833671510236567687546367977780511333457682374892350491743647389579942124576415698210298232469266635442967513056813284214347084410166019712338474618612838840341289825244822671906979529068317142210168830794718669884929181227000378232097781572254096460899694463194907286685041817836659759886658295097330175145013086019830953073786172153024375678652017160513486628833392580813164284386060556874864530598875206766017639512648259511909643131092615964741449276442599465415191638979111911943488614319486447276687033071101954986314616261932172688787692242636740284595352577298564568562173778293153033264067023331460826378956822488009013379864018007870288120171016120664852581900932469173755615641929438874528601542956430755087805175049987647019017762947832977741192314062220752300136658881726435207735812209298282165302603382713459891432073919508493008945380687684715045991212136662765099114222345918650120003877186143747995889232626356710748413314136890918749865255537205968820299101554541970431753062051783637215162739854865801844189627349171782929782636766582759725372323863366149386385648697770541693639938406001244859534675491955851362535463498187328512000318265749942613510932423893131111741128309360317193833685053020189251865210055830700289376927534696868986299536941955962838857378142728387164390837658079724125323925355665849266716560629882741082605449051779256908656835719759332949570369862046646761436208473151285074725074129154196634624548447707233435438978688151784565564240854134889821824919012808893357452931360948779215892934026773417522361315198570657746258852724726075160524682285573142993062618099359668)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [69453655358316969602042758478201659639434350165759241774835108242058172301945311263743769569535302144,568964344695332614979934329345472856235482737717107175111465666056662844609813985701846479830326817430017,568963797382029457683414894478757242680916254856858203189756620377891785440479509772025060565340525795842,591068275460016622355105271551342306488579763122835536801826273568118528430396992234563760234070111890550181683370499,38944762012252443301271327436413444,238730696688124890457894319107146860271685822941087367402228455442810167246469210393811461,38944762012252443229207136328718854,69453588547611017783619982234078169009928621027503042232676663421697320872631046845553118582208043528,16458891953818143569227199245614054489710500367,3327628564320985053513079098434053044762757413834113505693703331903309989587196434,8478221253777267435850189431394115201176123363578027183144095098587169431660879617916564572051989,446097317110909466358946327,19472896006714202263328637526120985,69453588510943375259495464945403280612093799270568614694321399961751555754726702876480538942174763547,69453588510943375259495446851895377938091458249397487494192458230710279976087993017557963876507687453,5546274849882225553863759469089,3654655306988344917686420806180,356903071761135192403415331643026676285,252567355884477956602740941975022901823,30506011848044368562120718799247936,1269208222119133182712652646462102258625907199952820802,568963797382029457682686349180010327149902413990541140263609102157573121514033488966660712419746790873669,30506011848043777960028201499138631,25151990495518135063633940775213640,8477792276934305871495247855011851178127782244677308030443105699164199920808816672054880564968072485042133578,4599945386497735098097068380025635339358519991150576313098596883064495463554212627390761087051344624146243700793884645964,13069553010992042246355860416995210182237063697913593567825,103857689066296004630471642159455221475751278154542705082178130,200727545178486507209590395297667258964,38944762012252443229196140943809109,27259933188061780012963483808620788159259570898888078569352504329553237982535402920539,3564770761753846323716179896904822639880612516838405459308743763740056644392065628,8478221253777267487731379225222576479478295571628759412708617117595303412180539995094876975897182,1043087760578360752114707767471670052044801801827631949419630927728033811233006811783506434656,15543211431825572733379644272548567831738589850930881842522911154638534294954791148130,3723877190198438932060203424357,15219930338389377571198833022699875633347879913258272012385300763381912407192076898096290735594089,18323786499961828551177092093513273605358666507032421685101621111461603120703563146731158800439916,281815159430835933474880638420690147954,18824324472458768444223765541558899,8478221253777267435850189431340188725020123777035029395322344561667293910611234441743507539466869,2285679207665664144912333051331608947923287510903030363291987287613565567293448355538162424441,15543211427302223162533956707229004965980993404129983723660173340688907628984245951101,3763604910482614933174003079806,303082807224773112025065313769204488831,9119519460974073253980843329112511859715493971738436851062112014636776004407363517585171908104391256803744396,142244596290228108517109169756889848481,4068697933341327284480078015332582719533547781060589950803906441709934039520254627,252571250107121857723318209270058228388,252571250107121857723408281260726327976,38944762012251705233330202360158889,384493641742457898435211547872587933806330376910961422609741478629432697821909,20446788490147275818915402715273980,27259933181727522938699241318852087167318569946145018060630700307110010766644372314911,4697654129344748103902621353328663153857425299672690103441319315954656796562484919168803446529610762363706168,1383044464417121757460145315876831728475016,167499928754901619341197543169636211597,167497494261553436855152345809589541777,2582562669242246017999056984855289353617339254078681983434873606387335477910162635721242478081173252093143208861496351662,29141930748062120417213551584393758077866146244529686580064443875451847690678896434095,72151925796941501508868743570296594936585643882150414881477988433434344632827477292242560916460265582950044769264,239228019924534677099807023983461124605561759889339535463775568130798535585825051334941695]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 101085844892484807221798744063400458145064180907262734378118984844136237818202372900201165623464014138428515512255585233920205430870394081199047703745573124647052219517413061012156659705620444527089202212902458172492931476852939008630275126307797860605820871394665388714956394442090294661710191486285134570283717064757399720539994333491848727260276445071121743787994847363819292966144289049185998471296236887473900173332285649634136779504565798722105621831968652466207748094589504232306635245741500089149740006842217386247638994787257445684255438563027706079434052900894400108220824832833489067809430395050669868563396852313984089186680272630224102595959137026442052810788305753969320575259897969201541677067914269337454759302309968436016288807204071105383420915762489222333187219176516726852927072558915918729881101316437792434416689863038838033190137815501067686110479331188222159725347747718057902138087481603400805364178931213171433311900882427578716035748478897054772823804732266102024205827680668185943170335031615441106765063164691763889667323787842594957841870769505079118644791760093499358351458533498443627433941157069690441014608356220738650239835500908365781431564895338607554021696150564143269397472133662509642535142963188023894679388472494823956641374442279977118136367843953265788707553568994275699570530106421654821871162117442009026258352849931987793905319409815180013447347771355144164481508290720682372287962951710343729815731285760805588731167378028666932086295265539028416994561313304349187437347418072530189449963463761394412633502117061777194158459755263404481926713191776940946339703883187435884063756074746372706012063690134475576581639880431765647847455748720349419050173004226769179025749167711355954762567665025114363178092967343226016873788867366289218980204856151729164695192946005939722167451146475325858961272417976514008972914150243352693313162726472770520273995656197611575639910913556437020008468235749855539737534185874100937759771951891265475748038255842359599220705752745227184940508557342547429374560752579660835703515078161219023846497365423679141739221298868412133936126723034242787837944399102233237290997471737573784437534740907869112629074898258390706153698716056262086799288205098855417050019522763386584874071037485202893428886058635633416398120093152147599234164539600696167130865195646592929960318350722824097074371239205540607741395000897140619911517589152832591312689668111714397740458924713656967320883846639081275391398166274123128854424391904048797440518228683535284909641400370163314688630868868738056096968129674486842959332627098482694948749932129177820545630362160633751418271882594156324892057900249556851758412925386801741260825357568169509423767773167727794092540914343621842734401883912823556915677954157099143478118351062073937179152796624881693591361084495058853500455956229129662531502321046624749599039990039191791535388958160373500341125763751497511426405247863358964379951785810506615160421108770773261611070618917641865874747087063397733835980638262302669429982)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4697647407376625046655502488081418533387902359305918971870707227761595593147257966587493125915480938586577940,3723877190198438969452727540757,281812644075325389539402783025867791402,10986197222862293321027284874193653306368366917101888478266,152030880800381997636269686012698347832034353747151004948879089716657383011119926781358284377848814670,29856964834787577560138378168933469,223313372728481483955134479000843254900790862698661067343699366001354224894589591654505650,29141893685547307504365686667274027834941614855135783681918179661239347625066363100339,38944454997077333360948881503820985,591098637473604286793068283051438497861344084113937641835156405868085878258214274155589930208707612489361385022659773,2923762594129605200049188276195386114284737,72155595394727085623287326852518726529035169785195141464809483260126086594140381188460049599338996276541943553225,124842218370756119799650961849135634515479563485181516231588437031267129976793540473396495,31074691792740350234696184156953874,3327628562995822755488706519607029804597115588243173584155934631691850554889477395,17363782899462600060539655248452885,16714488300617575247801397398773015,17201523622633386697143679191653657,1143478161537577049462042855822171473731493466015833373,29141893672882326847722730632893086446713619764580448457868398556505479293606563159326,1034886752555502075490317704648369489742940433213325176761384469714563071698852773412311907641816757050663,69453588510943373620175882857872405212701578275176076105100344626408695252090635991583692489974979883,81961442108624602409823025583749376607171906880176583989206316,124842096953950354255764636842882448869264475578794024330207445857893775109409913066233133,29202639150944726617367216919298507404315325576578567403437401924768737189162206371121,20122190605559227364356644617624883,2341280274930123644332304671070783234546996,38483182627596004389643719827210962844547130319886925745379469969301801225851151458859351313318154214268028951861,18824324433768419273541641257098552,2308629783948037367038113050142697527188793,10129093363857052643698843108981527288900562887137036548304224219876535447146992020157291820364690727053303101,8478221253777267398779531993247425196069133637991076915436072636061610617231152075184359241522495,5239115798283600255754321829184,44461577443790872061713877715688769,42269215117471162128203851665415490,167499928210140301176461889275188518212,244594665910795544475209188453307161925,303081509101040876746742897576557944134,2204283806685806284571360881985750116585402808809723894532748257637852916645665197190957768008,30113265194177414583089968038080451565075950879426150363563119989929211813315130694985,1043087263072962078403102230341369476338254246668823709701171406351152361861349799353853943115,1043087261798070788349257201332649309824699165881270730921927480018389686408631742107495963981,38483182632078227770523165719397425989581417898098280910874263775867445355056040643534757808815432589521769831785,37930559479656249826667,37930559479656249564525,4753999269073784573876480515504,551666269282003728241879438007207301664562527052211586440922144043257360323201735249544232104553258998106798116347384,4519250077807427460242636534857936760562750981720572893027375178094399056120681076717157425367165686506086957479943577085,8808069572154430106661042555627607848193905069080372616491726877431679937843983566335042737097211392195567102,103857689066296004630471642159455290829407697806589199626083839]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 68828467263799628380745462480293675970524526480319854395646981585413788331945731761889922483588297384662537394419452518321498096483749723820079297020059278901042957768761141221910975655890628376691972815135847487067563441411459981858245265688513840917731173772178054379170728187430785894486498266713068848164827386146596850671622322662746361149816121970834163845739276641636509761272308663795075605041488117987654426973524906591945610002872006681497800225848523540354565822487520553346236944754875286623547168765271065381850128268737542521386390067359598832886070729274983849147254071708567313785187101199022184558263561891735286483184541815471038745201616549443691607509569969073938680870189870262419550802821167779439167832795513520252264125087835163145151691663660989736236691700722199738376800661502453979607932855369553488664420297875282850343317552851932807409734131543876014846523220294712237225435435601676591015959114711118756350819759410581398655984381131623405010459169495791708480856997398055441424697945542124988323751320775747137176844244710766966414398921767515827800385602434261038989160745859100362713601583812656595107144343845539249117180294339413507505874355239646000940190083150750688097563477181583714654996646034588615218577276753336025459865725165432168055818033182151294070138446048096940784851864612668260002617967535990606311315902657310071523817130048420738385587796143593873931815264668928096600176540959420979494612816203733545478572901800894193536969664882930599838687059799991261284200193549318063288226358924587009516986123899157087075583001007656903481159712863447165240611328262390140332676887897864915880628695740344105737298549751640968027263636249869783401599251737727147648424414228784414062678736181763118915051700749756876445372543309458417144495304975582395968177357267698308136887475814881765340229719557784761418535312635096718690656622818992045198133045911264420652448415359962196608007171406301437781738263925156919342494056744360519455565918260564074490257127908613887162733771631317792724703846539923963734870302048315399400532975646323172645767383791365679739060083953177558961358447046355245888587468597853743491832894055394894037313195843748482969500364107138773172521028106459605626136982083199889490249405934334264052277923025150684844255159710812066671982124405755985227109104936574795742242697082925398993563728692731045596974271680966998716477363301660331643071992254288615371099168656341942789450945264569590516096698093357855802714673139446949059152303367723508617522375162586217092955561508610276032714802475662160448428702988369682459132197216787228695948305499153928333634680382284779437974560936459850074841528920004541762611970149278263990527734084052829160580774964208899540295643254970544918774953508426266147166490872243980999490868214263235192769447662487547209549255721765359295397667078631760454319879646107886324864103889322709842394524375006703595295015444529709658282779299065045751120174035630189955963767578361099257129670611385512587628146625)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [272548373044117512981823328709884073505234956891762220584090024441726081673654328483913217,16714686371023860908689361723760131,3773490297204823718706817834549,170161630466852544761167226254355078715,27098557114181036624049580313976422,4842031312719038115464466286030210664689508873622087125561329836478362502027300830187124667137533069540224601096464735867,16714428879495689549535008101277321,18324967990277365528388747686026328041649994788418931744580252250467214735918502722140727177125580,8478221253777267287619126325423877589441110629293954602673381912403405179721380470617189879226081,495762823700315351674260341500507386547001601916600096834301309069508520189666,2236876382307032080157792682585813228665917745858905915129060597628964706932823061259464482532,226794635331472420263380865619689475499452013426958086252764417988034878127428951862419175,2482855021561657932582475191281853432864488,343615741612568160409747186292697931497,2236790343930079621332407921653358222414269338560181660066143205005972905223700549748726701802,684692235069670642232395090788498405950224712546297243335543383513074354893406473565229349682989029941336947331178230,38944454991031671227089842405809911,167499441442216961070835467190312410873,239227716241717086317265421823360290768047123752904884040304632849260161007827031340359423,37484121499568750956658012177538816,29938094473203659080596152629403394,15300377815774006934279591350949788580183565867540159596058458450164432013892437417735,23366871025121762678820335533170441,29141893672882326820741392406497270973498545476697175166420195496275124977556409032459,29938936276057447385418354583805710,29856945022911246148011396324302607,15239491554430982596887192822126863728198727136883131718082342910314133744616895422230,227315350190595777524625569851164008215,1043087261798070788349257201322776282480771929628340915826583376988493271214830249733264776985,124841914813898610206897688849955835227692290002242882004997645330401565893400714229849882,253903155390880393044392170314366689052,8478221264718500142599584201084368733913153554817118090047519174431712950240282905001713928871850,1146880551516748076307247069820454369654480091577582618759284150654952766712357642206727645245985061609389,8478221260242591014911504421685928500591765993913012732871389717467537158201847431888913549074358,8478221253777267398791293121216006990808207023300691676701443378912623096586954790553012582588347,21156353386434583802085403872056329999989170767743734696330819381340504335898189120802692662223447926566151515780354704252863,1731605422102683929448972526326423754508673925272848181563506163121869431022050197553502494664,226794635331472420263380878783725934069100350666711546711568457849921803196067858651291593,370019630587753881094199752336373508446823472557706932976153572786870821330891,8478221253777267206099686250958942945693643886536906725411105364282047470593343645568547676069837,8478221264221176906172608676777405494366902039128034203456403494337086740609972567251197303562191,150115300918572582687634171406748268155643425272910208266685436742185012733178555292805321808460128209,8478221253777267346904676014929769646309454953742163423618408079977478499647853462564337633828826,15239595305954840762313981791258311784482355166651743912393657701501551272063042592733,124841914813912178819157381590514589991847297359029034010659426378509995150479243120746464,2221506862812869276927853693767829039095777,69453588531314729972803276794032569511026882221571978177279262864578859900884506053968019301809102846,1897364677730371582996790167878077420797509917150007986492848110999990452517871615]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1387704397692056472303212974586996682999743998421490205883362127359103980296417300005285396854241773633193275863921686891809857987750513308805169122477141765177352515853157481105478121435659471631160906847274252531907193918815321154979745860659654291249683645649789163915463051195233699958149987928006570510591437885041275897530928104323318090571551611605725146529498508359167107721878096090981755815382270487317515167745650027903737612088656147474453815959043088482111624219812917576170707939855058704930168001339436334210061726388349894845107469508808294564196152500670258115066214613991522717497569713648267315471595287056405251233955728978867703850147776990226892632851481562845416413673018465146321292356409590543689615793188697236250339201309833217166292400332457103852819613309173394326225805411038250755948962706175538511902458081663318401233212486154205891616151185835143130205886992631224048430641339251948166833664752078257324852039033998222854558463903226860937112924428322439521990817313485418447736876195830953410565703884666922728976743400878004163433294898794256292632874419005444462548323934063693987482456098749396406980796015895857053392329533177713348047428905712473877626255361671653975672977080134772754948180583840293442311973221250024985558445661528388015370216042462495243901949185974076952403003616712890754110195289935128612691102354023062893540799479097808757468337307144631644840861622067874491184348426273903427278009056238925332407632831849141493426657749205482690051519680695885500031940307138166045528431152498142850957688317921413746876980113325380607398535781518685933509730865153739887468702689039860524458402790132951695023319925318126231082636762561964355990050135373822644154137350114215046429979846833549024083554919153425349568781458987722061052138948002697990520170623418937532823778014916729300645432753145412663342610132438071946722970646531766400816581259722773870707717631329508941811381588943728718182818413566044426739812909647494153942131563813118390793346544089663352740624146856397239741549863254552254713836639394433482977850174973182621654245962306656024954704880010059467297529599180795582761986132904069493900713298594598218581148390098362332350384708311465128842199940371160208721695305915268463833264218254671185434598555906795202929055751461848748335567264769399249729381589181463813023888751607813113758555050637341049659862723328204602863481923236087468559363798076941332827359475346944397725136860088039663916457155620472931784677342572702407085946360315817094719673483906698871279062962451941740775060150932612544154234996318147129486169957794535496187661372107360733058380815826862315525171935279838044055041691269549434096965188582266510777601837932812858149656315601560273216846476107716441989653499848530861907622836090422928750898691310630010780562041436478810765789965776282717699746441667144803914057615121206635632903494168281868030315449028631830918269601436887829314800746843158538924315716892427044542918)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1034939117892732830432699708853731646277970725426706532397045110902493622483296143386997792885,18418567331989838239479334831399039,348932491296809660466281005539713425537,124681669332085781063320132005904042249208162055850215303012562230545449459770404495748926746085564566,227086120164856053323832362619286202020724837898776939560190830042159655428258,16714607142861346644334175993766054,124841914813912179813008857174664022420112071381555500879466919050045736001856167365320873,238730514562916244295753455802010387930863879163759469131130028555220206943792945081622698,238737556737650562563635538849212862684710551556968124777582810367247655891417405808976044,140914881526516225318308131789267148991,44866631352098872689025820943098048,245263174269982397153456799217038074053,149554864053773351615861286431988129993,149553079181921189640297894671730549066,16714607144068501486533702535618904,68632568485854675892654555146489443021047505850683257411663741010046772638205707290287148045465559412,1075146929833856964441678137786005005649153782024642835708297107377693061434417575065514703429917342802419,5578739276182176345443279759994310575172954586084494569335443218363160784204028848803429996523875621232360711548727042559]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 81809592164770343855124229655135503871273991263520668224666518640575962082632851332112705945043776633292905791054983160189511992125404053938381206647958223785675409877049352885269437505461716215550966457672600915501406932833701143357917740909617668919766685168617785161919125133166889937439731637147076094537416856443620330532232401462985048660013240863632916977170840061468582398270517034008961272210268980965532595186780969674742264268811130427377381498359340281611640806128837392369499698084538492314380522836065973521091393466269729430530956768983472193138740420394006526161107339665456552731109790393316786777427833543059932431343050465649306620447984700780705559769516284420046496624859906824398336109608888312505741801046978312244944220481559016410613131746394163650993779172090539322035548174242791366593564022512927086716963744974565358916264636892139962539229575589156612478230122144137581738364485602998308660942529644637899075600705311014819501592650386279171753615757734607593165292118601465564282104531658013249975957229844711104309859512713618903395002244668323291213959081281972727371571139489813500799614529138052100461821376752885755491177059283026931906156063049899509307453791689266322610268871055237621320072257455074698698270680313663891919191542762910311463450921942017832484125971799528810445967430845221211186786434149412681388701213428127988310711162124278228139566022324004878852537915664089786517100258893705561565988610835372970555534159531848551468842939633709526130078804252472476482405851250777117698440048460853408065270021948170397230075818564558578137250738436349382906895059717562065592438667193659264930549081208375751729890202432705391796455365703218871722094310239921919695683309363410311738991741916280150441427425238280712449116253108449991426855570368770248468635648909562977295852330034881426763231254071430557684412567996299063295361435220959523008319853611892240159354710029679892639489587932402376280619297741136674899025201071431668446382333634362447316748864512915015438109615852314060401235544833539788122225307257010651968626858669736003238105173153071237842575259709900106977632331927721992734526231859349585326040403965017175154195701628968070340295443215237648766173572704625931934715826923034604869740869770391796222064613398456544917439505581981180514293392983864232910975808813932813387852832730001159941858897853851552945963436147415845381327185605881711143273151898782364946503380158207340839611779808713213065543413763681007381738696832007817844688610988362932491547691302738649741655494209875575495427817055912811187256226336467442766163456804123497730434527592813755837459243323845754310173180658848128113777898049289575542059269324391011743002774620706584279493124092971389684151428252630922675567247639166620871716882415646536184590948579141817728327454107158067534549146057761066927319398172243051002685421289177)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [68632568485861141398180950364623514397049852096001812031923873055856206182465374286441790835912876554,348932653486757012514218377358037033484,38182514090475191950930306381563219901455691219975479522663108952886481926171300825664847157095421513703058678288,124841914813912179813008867047691366347348324311370596223569948946460929803348541596508774,4842031312869344840761991579264793868023717301788853445660651546367527003092729357058405590579755034391913073973062115953,4842031312568291033950720724318519200757222808572581689795157143842807165574013232897701257340242977209457856485708112653,21806570414999572904296042122498658411928490539903437147600211383981078004955946290626109172592240552442562126251887112381633708490334996,8478221253777267346904676014929769646309136182695580314810007122064444303026090914296796717097861,33103031852386599208192030580417415,33207039987304958010250,1955679379195920554997520869728531390384792110060781119819461389252250500075405729964541617036,1026790973987394886087625926100095138019148227023782316578835511176616771613464615021632299918,131243521708234492729697038303072211690836474989775442131325778499918699159423395452409801578108789654,8807603649198956252708715074392067392226468788526835428853005209458635856631850363552212525442367096705098712,562239368134643351872490282275085605696188282033551500376680876802933878774188209466981659774933745017823,136924845225330047798064499586089624545,324943220838886933709634793017221059822860002943210455497262065939214923073957837136478676561583067499908710867372218864355091455]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 359193381012519513513365437433477317682326591967494647048798074191489567541540552151212744073926849991532906939381391317662688349140611010922825570099255342755178773033853197862400383264134433162344546259452405787894314779458401197336265911971035420027439001244800677912386755574279643063896985685947468214869545002912122999754181658282348478885538843603224926784128601307377507933810845693831280604558856769467525991534225985463923677511091712676484269074355046932349269170258896886873025140797652422640365372526499096662697007784187286883020152303680489711911905360402920913834924785375053220984879153060425662921993670085132222945824042486984631115168419766863630357304450094485977000600748001387701917143332440894412894630074837457956887229371816318837837460910680793721035042208961851079277919152744189590965016364773812275477037196129025868941560825910622682551373168299111590151519568076489487088162198133501010122624833334476113246785893505268030217832042593717288118035328865485088632119213507921613770507880364660001595116462371666175051003886794990145158243125111430970560126746154091984988227770514454634269267680285947460380371617972542225996865506623335158128999823359907172585600869498853962777380897508668177365455269474011189504205542983907988666873465241118226010178183706880047828814066403630081766542137705264515459443871221649988111625272824638301222095529956437795112736718565910661595623436245132243213735406251806251255565207543049523618629414233905367992599962299620906852084302826200003379870794651399010956332640338017747969749501617894075903584748050319488122968636857891101170509424279718248270998909319072328054855524489646354355568536323365381316609183687915362717256350201438771302383085834705587473235384091822978164307205177810523751999827707556457253775434127857218962529409313650147950067861651967023348507212685396117356963049628509055876155916858425243452350339236193353463451988141910271721684013034312277998649561796894321320481499507606711768148290005594665888911521636000321276988668529758624263169469112254480074055239048220149372588118068063517455258471605151124555965263789820683061171181840067055712762785711375468096835083754473187971629813277618961056686187928695574797576010783770379749965737789408313716451781248556308100075591813961563430361544020007816350707735097200152448878486005065578313080184207426832364820312407516119840164338310376455485027136113793074745164368169474465549832016260653467658577432100843885901856429807455426885171017517927668076114989540854682701199253092849586930969450117727197164079760381031626828977762032488042154366896109236645861493610792249110348670967473627053355099639015166289209970755136927456320785965286675629469894674271835062163211585777935473955509427416423851173580897460930466906911666420373701234306505640364)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [154929522197328192671613944101816335402403345212507,1034939117892732830432699708853731646277970725426706581397705947517632361209239613561620243750,1034939117892732830432699708853732851530609627856573316680151798141064960875469864627341469130,8807603649199657131612469669842583549998540689166942426086100748428803215596518926795545396430476821871568345,124841914813898608329339588272371732358096652735285909775192882896108578608089407484601829,298441542800985743238490800279943423463,19472896063534011311538107340727784,20446709237798127387787334641034729,140914882041501700103051437748045522414,297767842154860811782640174700135720431,1075146929833942520948787838565113437848444763412695385061942864901935481801235974645170593201341769819640,8478221264221176906189797558928986485766332753629143211651312938987427946273458918423267763135993,804561776919770892369560344910316844269002518382081158366541719307912312476188166380669776035493684036073020574561334344020996431727328633012704011249362431]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 10290382644615656634837366662445101983277545774739499692810146178157973755960041031949726390080727572536960199588751192894642311637880657394933267461696876968342800016397743417301442353763358653836772562038390532727282079028262543763005517802124705274497444168493186887982613098901095370674191051174400521873121561537935575051979497969482281008321094820864970362334577979277523167321351711697893406794904993570197485171249698166277075944978284478055606415476969911968197347930453638761288211905211264336445861578572132753657884485733690117362089641071587643295965687635324624806858502611837574027653672380874610121062286272873995439094906901013429141466028525850957593875370894530948705445771256428474829336079584119586629878492938132191647691721394167759032848609714395083598562011333667978453478827350006646827255056272730763128062721647160751069550103215019148161637132379533745925340353502677810882839906498367311253877413470232954442940343032834528640183717477535937461904668415015181124664980221992096316470092339808362148008871313622192472740692626680790497751603911277688230126318730337308041750389169837118199637644029088655720812904343404783145897374988507690319662276065094385960742568244866081251545342786736310877369294687550344162020306563366734379081838465607038332934541580816835480864626072683555095525866535574917166933549928476750758190871950318883566316673444489340028737952546014100931686611161647541960332091936980155457941096115632685366893841055171389269036327185868407900260200050955843230454359933278376107353592841900049008244683116046613988243583271177159829058826289015163286519884466263282979634978810495385069713621906561489728489956345849232486386810332820773790314281597127042790189182245324088831027428782688559188440832690735094617842431411940472980720615508963834523618994575234721585775603082980872223636321931293530659375691812571638233276193531374652722063192872978711809493603758871578380348410749059831831454519675261786773909447087263953270972991301910410074423008227504754411998557203442285710455860715696999742029272844204285878501832063587284818586272902371194739537679987639914127008438190610405211038084943897976926818009931909690457568786034946035305640585917154083962201344133208081867986795065083956033878299941114870980388237079193573048105332158713236370777422561596923823861350321487490553002896215320023536472172229679930399541433991365804864845833891939755232767364121327825718055037194570481410813580607232550483231657835390548098147282566666741082534626503115364622343031173096570229060596929285484368494053095311686350753378360820189451188310345238271851622448844683429726737891057364626272881408467511849619563657659146198923255451170788406410995369632673942799567383875209649352423498824633639815067928317729716965956402026097672856)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [126335341539640238089929163678434038852291348318689753613650676855219958287758331025139323,304683694895105715256174206,7339757808621884897759226112829209113222070846104692950599152669251879321131718581797258880543289940172613255,112496207391879945482244676823769701351642450470757402611754632,6052921093618801896296060223403522362080764750169966634608489819022988,2079974648880942740414072582413025898374797,281815159173340778526134768148231235214,42594070446435732967936653386688143,115932666432955225457022848131715935212111596821495314949386034363838727783690935333132293465322038928,1496748683559338275923789573420080080966150396565923475,138253748573827632040485981406441776792,18824324472457735318339504377702041,36348465030176330060011453984810650,2009142084206316353665429595411869469877916,3644649027684030463883810875037,30830530399284352705286530546443936,2069001871613459173593639282677774916888225,4753961791635416667837070059170,4575698425240308019120022464165,2236790344233666123428636637883019886072939737210507118860504454273865460088248283981977757350,3327628562222584525128159019656185144886256558900737142385355123384248233815713447,2236790344233636478841890354809783872058052269455047893276719916829060416099128274589760890536,2285679207240564493511947241384804683271142934056475844873016900909504552632814038841687549609,18323786499961950034686336718360499805101077295313754679731146444324438648104072350910183220979370,68544472622974669420940592987195274839432703381265371718241174645251301880232776851053004996066827049374550599340,6484280240293212133010732464795836452858959060930615794306147583010478,5513722160275789100402719921663129748608021861719155184986417614038703,2060145019191591904061881329328,2060145019929749903983484872369,448722066564838940431461504593869318247713734717191180483911203371200701277874,273045696317582577983534817433583713228627103691120448841716499248395521757972682144753331,1211826592961441530020188036423034007298820862350323528450110534782432193709855408858384171023445509023412,350926333013140101358080030046031259318,35420883234627208652472,2535573241235889011043306940090,42269690552945876025454252550170299,18912295178802991661134153389917943072250144444,223313372676603913767996592618901629218581488611385677097670101559079572056719344591447741,2874788522477691342063081152862347763984074,26936109643867417779956117622105804,14151936820428922529993178440101858405416655446926221290117179698624269398091532904492301473294029,88065510073558098287883355356032393704293524580070,44217762628805878349397486129555175,3733917319425180065768449550057,303082726124854930800897401726894876401,3891085565455005854683798071882120860571209884847302436289195473341350173095339765,49585529598925225134457329734715873622135793031519940444627289488210798326,3288214185357366171002347071224,66690969646166463485612834520920711512727528235211771938449153,30830500683886525986080696978286338,121319088017330268441941222807873188454673724581670,1069699889406013868998261843753,180781498580257865092398186884493485866,2482854357028740152466532808236059096000299,2208725634660141052526170482481,297767842471780715837319056215852984115,4753995642296361760984998618932,168823867890271932432251851540283398302222680237878,42269690548109729736927379731916601,162185288936490540857092655659634665274,14986306752853597353883450272285257536375813370726585297648613869790927081097227958732204144338750,33103002166009043196203233568368449,124842096953950354255764636842882448869264475578750468187241565734570463159658646735169346,297762730957922875883280833118063306564,29202602073954135446599798954967996879569054515437843500245281008652383428165061322566,42269215117471162038131859118008135,297762730957931338363946062532938049353,124841793256283331328789036494836032600017653775700178202158568176648412982637858020140875,26505739296461007255772371346425642100945955036059076599927061527952893781,4040897443360881755720910546775,198944534055469085746403202643537160813045782197144718060783001382208904829703919506040668,353595012795028115630153512276848650079,561542323011098911221482957625262250301048520136806263319243247952197269735306264141034871919627477355870395163584357,167499441600669652384740437931504215911,3288099321908715335158465963881,23853213104339695100575195242538858,68633302800673910571313540075774352073075065921273041170263599101155865465343850238909870729692718957,85176740493676595968425224789799850234339241377787781738702705,272033990181696795770824562,546329209269126762632302446688593689638892361587204096438724306806,7185372117009398029274453119819309335642628121213823821926423788103544,6147526108626500119588033140496078706374490572538022899691370819626874,83235503719086902579236669465573961788670983411051816688167494836418854889344,220665883638958728981813157163832846209,3307908780684068553995091126146,2177945404801116462586411520497713007830917,2236790345265708972423555206808984024072934156364285752106953574938890802762041185497244772230,30830530399282434243902862874027912,4753999269073784576075235338121,278644593320595867425281739901218278747926050733860478624069801983688388487051,91720334820456869153268938140211860505121244850063,91719933325354258270462198894722114598664199481237,297767842471780714951893355078451472278,159525615792347590573699893208706197406,36348306535165232581810368572041123,4575714142751846661379248826276,91719933325354258919538939636826405788557219211176,28758497027522292291562703064164067405435980856549394461364503493668868961050104391319850194550045238091539320977472538912685,38633489352893256143005908410456176103550250941189848412129547037695083555673267434433860001248125236321441654712,751369693801302089733476991397339852671764276279519168,568963797515528647426832455047263194192206878128627319593873820347097894296606356999189743691243993540580,868876829832191823482385132891662912347904468652461447409014745065,165130014010174797426768866079222340326900875241549953179152489731336152393313566752614380,16318418315821951792586005863457142500834967402399242074968128697187337430663388098037168207824421088337386672126428013937278052234941475397522908046709237428245401763826740796918727813119]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 13482874209066166747415612826680404568859347547433249573160086856372472173939548933308098924190105466264598446748174288210909878723975420895742559784165859620254579049302641371920495036064269126015723795015736406104654818294027059090454648767716839578683765667411838984417205745064390051151786226485575227084423408121864058066397666453481457818438790271305049417198373924022398382044422651256770292353460598971450176923763029479895729249430973977359776364359916189495526169421772626051230188254690043270312117891214148576687321687094454633626731048126566349280783869668387727837249192607440922105688047952386665595845916367145836786036679651119931453321996406514827705503893179307678955602445520209812845857623606780091219716560677276142122338183722438758776180166617294265100101065880786964861244820176266862832261437315525068996392454082795334004790293235955973320204662718887176515600607305570832539929888739658617575451831247480534174330417021979521935977509423703979936388849335380964383670850691624150192511307727438266718706669657079462353420637662760232934745951362302344248964539217792686404953566696375570108809017976014852557568324680901033471833059903809098491646419487737006723563349849215242409406109403978827298162846879413201145014880598200414487749910486505522848566477145153238682560943454328494975165863859039074421591968894051979451866917257305022136209938717134703929340865179347212794089572095043172640064401375519660895592750689113438740810429596853162013837486535437674695765487869061421698773594443057586836894851315277395803556156465897734392192835866558489541188993185504662421012695812137707544066600380446197267566570387264946742248855144031996064733186716212163673136283974231981969988542847028542309651796077172818352728352492370243640256828810062594624900720307713662589908507894134914936810303971744609180530003910040552762019279678721870272128360913840289449161038436737274898938390218103338817644095930274705878276093414530793131710281003127764336013757075411169224577563698184977866187338761580198068975080000332789302229878582632388036631038478664622417086272444938425026985069802119702653153535348705721868871873028509630006005882897328038115323932097760374904869673641547584683026276521107338799922495111656736730340093734653276885434776462149492005221108887382284781904138282419500584829120982867302532650613951895682559629630341883226555759186438729329664458278280262083539336164307464345212057719364292594655025472901962385918336645432488534168761718225854390485503293223135301056194400931320428733647398169188775027177904512825035922809563340554923158419750521110695148832771117083091645915648830944235775559825810820997971082651333488965535563766930062019437419097172578972875591096510798205373756615942501974987775245900987668625480915338846888402140086985388246179366163896669379957587395894929624157730201201952002381359746748691325360949099219482550649150066334107465206116921272585228087516296632594924252753760197734557255012850414994883794350764843737766855958112607023858232391621356249726418856259786689479318071291641480613452767230027502997041448788806867976020717047381217740317399060740019910836022128169562183927692460547017023087865966989954161704350083085115646214870018409647746669100961247622201416608351642998852)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [22068687851214777970012095779481860,1034939118681956910999056081067943876755101661053463102860175823132487404560316365371068229956,10986215169369909277160075917012649759386859954072221821253,8377990931119914094178094511927659564105554634881469291787168446715773998267663608063354354280774,281815158975264327168581900465689864519,1022712426550594123003260622646489174385473737653909110663348269089543596183400962794194217288,27586176753566502289896292148357451,568964071289044981034203445664401667644833499803273083933163714002924492559447531545336713943955466725764,167501876292100340451076643500984904069,50624237664193950203287518858020992742019365664557715591801238,3308016377443467717804030372247,1034939616672985752487077775895377082222090807045895061460120158436585271906497588902802598296,568964071288992017103018631259152642077830350983165489193783149295469039393638789187388194473989539735962,99641144941285740409514193093885733737625007077459506186430882,37484250257424161011815332364724643,265863855385767855564563582384811288996,4912455596463658589289255053734,8367632671535199631340007506430427335723101662686514781596357077492142453204589771905351163148209326409394662,2308601204166844907717575776044281308129767,297767842709465203527704007399515892212,13732668690003615902810059699139143446690659744077180905975,27831225117141014703784614650711494829142522751218590924866590540637153784,244591987919674398055284643813293206010,561516319543912922489365636522741017001012451750646714051848013504573418837614475314647096074112457733449264353520127]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 376251677194805118477938543315641200248705619220782254714118224143984196203896095926134842941322345328414234335011281101143381858465881771460666108472364876249762194781675375282650454192101205304491652337791473172512224614729796097513179417965648204128631325074530287251568758820663692539264554629453690220226357066256355317124259625040648299847379409604837966068630734140358012393682949635559415009318655548343244843086893024155031794170631390907599362241599217479665898716043454752943668371144848996000879201832671015342872207798200131514089802646626560449062418194408077558231418437156860437418427675046882091810512943350529474085484425092046188171496967382477278288245668369110249900700375093887102958383246504568725543535245361772767043413703960939237084420035497357148290946379848572087180549634622125927291431170974596540322652544848190266626342869331300502728951398301140946665917763772239400847278607541935857306043427250951847417456792062862739843164856673038724118499240648851099321830818667202177336534047327481891140418567204749417767016599864315821626846284430333063940650013119764786611770477862219204318794083311947933962377530215589307359686652315427058320904876228224027110885733662427506669821203500348049699947384299042245812606359058118833434329675513132432234830155969056854699042193932101699364264396213850575479875767325309789648674453552228297866584118157820424568952936468216032488707133407439004885156680953525324418854959431824712163191367484486759651181939562075049772099020477087920921612939391275534203541262664713655477446683770959869190124441439764090152858219451247548760265707164752338040198597027585680465537885726211402380997648168234302567607572051820336887000911898120587478893206948646741841516878580995098859611553877324633596672228330086758834882758450737505247462771028778526998186376615817990082488485640634873123008088584827957734789081534841371320457930098417388300220702996519473092128118571163857840408756232946974642697097663575726814657291809635433690226208286949636773296051884180063590622244768507666872276798083765266020166198480776474057098994156115837141222619076041223988428570635208760290036436994794799814900053784909908089804882222729464645884189832100492486133782359590054954940424432327066736640398157267853281776055766877424072741261973061264801747117029329348946231292082943116127735521967662403062318920424320207100128792775036499005441396492003439147139391321263298458526638975734228403300715246067716427142010138196958638667212751125814305859194079840172278338558408555303820263175783567598541473765786472386417056002331156110589410193397409840659184676920808107261873731407051724898408270748830523045153522408761370839534917450140010320120730622747731272739630470554226427988667655931592590100223431116046680273058100086683094247111976100339124545)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [37684467564967560282833374041873895606126164781220513422637603389266397377377798650760462620905558837832936616988946817624583,121319354978374359577964099074269142554329829452297,1677031148742571843706129654745170036009482,10544838505994649958043657768028899714310120952152150256140,297767842154857183824535631713420716794,69453588510943373620175882857872405212701578275176076105724890721860754791907474249405796972427848443,126335402425901581114145236315353647732188819219469611994643534404148007890238015170259745,9101552230019688428834180637509393341325406188369100244889441604480487152827457465832545547847355671040502564,12776430332364314321159258742718884261925270508752117771045,44284988404590072145707432847892921422083965247869426418734674833757711143,29202602073954025086061409790842046268431728186993561222143924255152905526346724944686,41945241321511058780127383565478704,36997254528934768401858205558516529,1629753623285944788368496744205983499564386272691045894935071653352337928918617858696704174902,223313372676603913767996607428442645109435868006108320113824646403702362758938114728930103,180786690887019920381739585985157638968,3268310416200443119517873318714,121319355060043456867103957465123348651404796472123,2177973983284185192088931761632634967272252,2177973983284185192088931905767614252428093,2177973983284353555562970637712553850809150,1005761326877189268648448224009280349852210371884206665246561661772228911722756917003862691457805540928322,40891873363220765341770686139247427,42269740065711301152138375696886596,1256606171275978238866414743113497713837242501974639341252364469929414344946282880666541630680089095580488,555406625929587861350407784037143353076555,8808056124937074326219056810935641108768840222038721728158688259636164299743813357680171661143811928050740049,4753999269073820604859635641170,562239368134643356845722646376570861443832821701505052900814560569087557827371493246702113869718487313235,3644641772357612848886253529941,21419521989665897448954030291266392,25152079700957245532521807399824217,1034939118742739422631007085361870468926205422909298812061568296038809298966154808952761723738,126335341539640235991676947909270049663976457128780593783723342228852021083027976744971102,9101171472046419716939565430394243345149766259961122653984000351741255733901869878720969575222915669153655647,348932166708926524136348511668171516769,1341088528850547181654914001239261407021875733021862756,42837360299877385333459056964807525,610794830793287987546194025755314316662330869061743131362358031709113709501734157981513170349840161004041603957140331,271180036964486971459933571157525801836,4753990806593047253876044770159,9247959862959268649291576709356562246916512422518972335255409122211206481119822533143773385843767350817729395,15421802053943064100847807167401568326683205471125995059063265439625841760749830122356,297767842471780715394615212848554453877,38944762046103104120243892710255478,38944762046103104066183100967594872,21696115886713367581569410883856090192613504910596813965339517,26936278030309866492907713909140351,298429941332000177624977537170052721541,223313554942615740442511707170352888021709433775374397183781422018647875970793069950905222,877076629774086410166747934271788569830662515753605264844727102343,1005714842826345033913243960015693047725466457697619192066016758151419610464763411720431213937368567491536,6770976878199772750386368661758343308599461396788748139667954776887993912027640172568246584979228007919102929,3644649025912980896623501028308,1829383148966739261589857919358554370050685101172819919356683371631405142670820594222193978337,552897581957239312367349148489671941813744057374378973933181062445160701191644581000397496749556389978218373153139711]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 74759428056303738089753669508336538912669234095694879170819665359584603269793287129630153737432745726433075515494963525960227438981082762704394308082392885817536354027026457529760144133518337165553934482130068612829227026686520358331075968224651512617415022682652326536047390621890927436336218779239707489783318713867247610113111851591121739218121513945851476960730496750097993245817763918127282726678032495237109863764849505445639398696571853797721903234188072455150025864467385750033171380535416676404273885248459910969047826720310339874482635182324522892469482790157265570811570493124355506158752852654495082924621493358656360945072289770949300083620899393366102097200134873305142089988649702897023663384512008665145220630430787612773720419610763978405895042109688988822616386990961836618086640265947248955170051754006076336814211213549317247741117523886759486600442254431382681142009159458956282200348399340871938027209454142574469292041702297374923722864750655726786704317820266056588975973647940959897670534103374727230229341545718161660545419186152290375396489244022868662784109315562277954308150371727595865587436440687749434915705286553883679350146610367094075343406884095060258776899664360746508076793533729250670186315768436966800348227776673373941752043678650471887923838635440256597037770669547557237375322467680137964494432943277765016026058499267498575137644612613803838675258381835117115893288715152056402256835602590587375881597904985353299237476985393177378437339387052208470047182266233895223702959641351046278918856082686078984166744699830873938537608056234758499720495878659404394467727308404385022851257085127166592330263782825597510712366003364420052509472064884507670238086829693204503337052309988851921195957729371698053575976393790773023340705308172856885032611471888363899294466283820538352672108467999117833443700203150812226737809082147293936862534993995675783374855891712525301526799225878328302596114931132262763395999840709982346094271912757700876508014559230276572093617597013196866481777546932542137232640283635397836334764379084840315881123159509293973970064858408264438703786950087371567689922888256238817384819891520317289428997056101497959839687805653061641470545918299405472651244785765510217845042901368384904686496299254569866378547938109980181793284290471918663211565546818731381622726005999869291505922159375532615683339611169118832129819073857856606147804742217677237311100894198727465034621845892817064609569669002750476862395220916925290001877595542511461680392772174155196065346891307433467583890727741485209309341806772472357963572030690437973920429154100108470981241029354177136678670190604752392749475772348074453948494690875119878096496141484831793773249260284583846711116177452152273393070555240455991967720978931491957372253638952755700687035634565040052763816077653334163173088733574170062696996134185530060871539947810296955828622536974670957933313580600121884452308563375911259902972387740797315903984238632)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1047162827177465488579187589473709616654515396942238468783146572362687340400100428987418913818,3308045404797508479761575783665,34238985495089327422093532638326002,1034939117892732823195694131521469432304823074864984692709153065478931296352707576979636989192,44542439653297771695887674085911838,5405882373607186541224051861315051225913473284028992895062003173043488,1034939117892732823195694131521469432304823074864984692709153065478931296352707576979636989218,8478221253777267287619126325423877589441110629293954602749620449445892918934017852710668575288611,895967350459632627597507714153466394223267557726024802370220104671147258946908884980408280951861104717092,109371014460404373486023890887874315701082465542700696782848751249160023105623655974264403494501985573,609280023460873688644576617065908672185220576805927977012878046243300994775960639447084513520064856698150,609280023460873688644576617065908672185220576805927977007761898482834893337341894190284872795070524402983,609280023460873688644576617065908672185220576805927977007761898482834893337341894190284962886856965467432,609280023460873688644576617065908672185220576805927977007761898482834893337341894190284872810466371546409,3763492480380742175149576858922,826535263452120697068648518281047767163020190037688981898176989036788806280436251149029630382806594071851,7339764534965310485278783194367432402107280085641755611269834258778733733939118736590743047283278178267802924,7339764534965310485278783194367432402107280085641755660321664187900191958112148191550248713579951487535131949,4991221952191477257376371647003923842541326965194161987647585837523741760182975961499866230430066429227281710,4991221952191477257376371647003923842541326965194161987647585837523741760182975961505912187765774875346709807,7339764534965310485265852425948124956456767097040670407859118095957354342045368755515960209379161952252702000,895967350459632627597447005752394033417228572617980975255675771809325896914205787188088385940107919732017,7339764534965310485278287024635143346452117408114843818585129374123448114025557197299859242765122696619601202,895967350459632627597447146561907146783705738295269020821552995077759483554426692755022271676761644313907,109371014460404373486016480194163127464575356999681092844218917794376790135286951322257684503141133620,895967350459632627595929251214370722223726452275325315383254961685918794076795365928480934707471027645751,895967350459632627597507899428951247036773212953371759371668178962058267104403050400987351730110907657528,4575714142751846661379519196474,4991221952191477257376371647003923842541326965194161987647585837523741760182975961505912187765770475958021435,265865964756390814444975775839269268796,4991221952191477257376371647003923842541326965194161987647585837523741760182975961499867263519796550120353085,84326733843337401075577005965818437127880820621897384830282138881060772066266698755949115453728564391086471097664,33103031852387927499872723498970433,1022703971083973888449474427725544380383978837265804356907612848992995286399041917551272799555,60127351070437190593925648338720740326921106409264495621133257762764219316000864196791694198726654174224703401284,3369364093051696982915931408644351797122153489907564299646676100760280257032672742911833557426834217199756216574522010949,270789515875589768483530598164951162653720371678284618895699854869399262570382503788910711875895231022767188026963523735235177800,1128899983360409920965105184128675805736554275777037430106119100172465115104466919913037322071941194198346,66690577303360200516638482261790904947753847081882024176364875,68544472600575307921065141177092409301881402801592615055287354729022159036143094373977830094820729639327453424972,1111029324953575247660422441102220866861011497603649923256552790962490299567360914371656375240999426075981,1034939117892732837671803538401763024240384515842163083527730426823018586682774771073787473233,124687443249452108611762635505652835007355730251871634443525001761179439786418344143353342364736564563,57981693229898897628244728921087358913890461686660592986772483855114939732,20717122002938959689330569297613063522967759969179020813724386685436922466818441596129077561958914325471206906883751911783615148262010197,561542325689905290049811810879020327420922589022186385150849439069502768120606664961133217159889669133392128164506966,2308641084900911383697794528023898035072420,8478221264719592908694563036182745085046983839703783651340180814923721466687794245683752762191269,4991221952191477257376371647003923842541326965194161987647585472371383446219585926845228284618913525893541289,8478221260739914251321292278669994128710533875229709389568903431869410154382885900493140841835955,175395094602661063056173451652223327363932642291125,4600125158602274935590680640098158986097344091846626320236217742083117668525878305034086849208149580749098949923636882870,3564770760980621542062772224426386799791816053446213508854489265239612023152848313,24831597066445361263009440772148043123949141721965396613143717223110142312741443218876,45617703877840022672522918245973969808829563668551149415542922448408796368257851060926658429700846231062401499079941617200577,29208918073456638319475421128961475,153399414361094935787288619045238200481671738444824850334498426854523756335796493779944998492262903237,24345929843389481391116684905820148496839355194234484799390284315580111428308710993352,8478225339785099284374141140134929057563367891319605897603540957420343215370192544698231171427785,42269215117471162128214846781697486,69453655358316969601894529225341083524739805880418084357494388696081381967561097006164119395273649615,573444107586028821276325444182494193248957339621705310324528118754408548010915127558992364204338882653648,568963797081648116696966610768725210915735720448009436430650477257072316866085673214803214117112763231697,70000501414310158847207697632309767527463848878406767760184168265609980039988315650535486255232298450,573444107586028821276325459007500118414096484945777984718101821093381272233708592235796166717466761866707,8478229413857051953356265774577768984953589570045464689829020944028558707042689377625897435246036,60127387773139475382074606395997903518620407000303750649756511362922690678437281429891127895435280673710442393045,573444107652876194872307118354747076242219483271067549078718520852750944546932718493741727670389696474582,573444107652876194872307118360174830425218679931547439001000766533372975078134619933091301920760624426455,8478221253777267287626364325014473091795473306160273459100536197711759926622467331623263527874009,8544983082801533062403283402354588661868008117936953908682678381666357216601903721025271949798874,8544983082801533062403282518917576299342145400758367048789201826026717737375137060301833249074651,70000501414310158847207690394972825490715686391503952434755369155626264295355617008071241287088582108,8544983082801533062403282518917576299342268006390870029679910652587590206581154373981619498364381,7780120749545908685838247088041019499347776880063574415603230042455449629332325421191368633285342750667025886,9101552229472875747637929483165845154781203298298834082133554223903766129187642265787353000654744625313066464,8544983082801533062403283181498705564569966920024766315817863903230870107149533955824496788221409,8478221260739914251314054720979928880263313926022623648742285156709762780328369258515572971384290,1034939118742665313881110114547341901614213400221518885739619386189791318059752338120144694755,8544983082801533062403282518917576299342145400758367048789201826026717737375137060301833249074660,7780116269235871491200123926107863833429683456865789506329211478004802652642842966714393068166694367683259877,69453588510943373620235176550518604014492344207214905328569133621283462641934052757071589176831487462,70000501414310158847207694918211725784954885447418980593934767862582360349453458696665796645721583079,126335463134304463168326997065552392684004698013194830135637389152668631143778957618425320,1034939117892732823196577676393368297338299646059894414557057324009121149809184897321247288809,8544983082801533062403282518917581236659629671496376320354042972781596100572293870046200400555498,8478221253777267287626364987595602357023049614161666764347780621794167357984829599786354568441323,529502640778130090335826133594492633381650809138315254903782266053424386992229939439009204520543089753117149074927084,573444107586028821276325436771800482060720832513162269768502016145129529409919029033706987697898585697773,74559915868322107894776917735947403839131835960519016972501599041768679073734021534695499063821055651546291875310,573444107586118451855873340339176076970779977110958570103056138549993892618648246784899781362131681783279,70000501414310158847207692204334647765329888831839763327737696569008335136329315495779113933499117040,7780120749545908685835760350205012650510790378767744008614326487868271845080446319753765759656032041206656497,70000501414310158847207692204334647765329888831839763327737696569008335136329315495779113933499117042,37159860451947081091712515110776307,568963797815958862357137024232051431246770879736540857382272404530204406903333732431191130131872075591156,8478221264718500142592347195507036472703565751624131178153688116007369778952776123906389371366901,16054300274295861588632381530708108028547719739967325816522403030403158982153079740285864278502907,24978190467495476760430668757238696766329662972,3032763288989582612308928919636215999606269,43567457720965612307584063237172735]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2867773512415836647754834480291973719377675035611031568859259671436952504155112061784264723030151624341448575072821570862148813931650697814382801690333289058930232744630884219731124891639071540580618006586638535344517393224014772231302055399303115174877406780815432742761390478796000279048174581747610246913719351127888764067424651464580371010325332214439081886234115209996758941729897293425705291430812583032824893356956658551186846746739634519974233438741180199148854894021214372636661718790008156136653151598303837787064147198090672304880443754020959905319973592007261330897644538347181036385206131283905747565110985368230285718695320881571559292256687357546942149775329154229274746527883897012484422283230608067508425203276117722350262194747852770087165687171068571689240247244239781941462305376688684973227493073018690014946519211179856346756762714022278746446145046922203606628153556911348662870256011800155123987323749859622918317311297863965572810174336273705102471149228174736038364239605868810587990762170421532957814996209484522542490051066809543375586991110088190395473473258173397560155944304421768757826256017877491276592439182797349512706993304591612145645399072912970339869292108200197127140540349115547384380943754368064985490433042391959404746889306417301667855334764010395619799771311865361304354566191425185896920228349819586483213046092478386120238799079997623365517425535491164771022553807073194816926638784657359847862272244537003269171970773331439876513602827555931810857093372646179741241944111722763131276434016860533968202448838497591929802123528360611512979103121108744482455971019379405095491082246314250259459373454104718665214134730766165047676711142374315019829312847897372797587435321497385204285985492936726011055811179532496202168271583317805578524368101139109841890728757087813897708190045816893378304738305595193499127910309005429249311604921745111383746664425567293465858343842253798050793983326145443589517300402557763063067547196639326899438324863871597329553334820941601927168589152087647073667702086871087773228357740051517412401660811484017009777051223074646316511243114269641930863755572582910726387805070638506024600819248010142808746221465944124629082244575904208182247253315725397774442441575633216449280099431347545758926910864759445019675998344770326144341189557364284964235337561208486550849082212668887651060334802892263710065568006892657544370138362684254943126486188810849447095050445004429498170033751245838363753370264951937004497132290187894047115596949170915880534910365685595448817211627147292070630370076935905791044190232080587144036990124486767657644004790717784214420984938475172614340095200277511987915851550766520047547998640795602413886733277450017262690471073843962231426745963297083604029124201660829859606703576299383220938866661351511975002417442070302882806661971128700197926883307338359144128980982747256065965666654210783579249739967610555140086591039643776061532247878957365674126407553140511895882949867840612217508596098702191845925687616947805969400031527051343697075639613930414685567510193281997064615623822944650939574042574065873977729841022734783866531507472849419999535189551373224507363157839373101531462749517521123153558177174598967178193788019852088826085025089084388238073410965118153072295529700992600491954580614)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [27098388713229707026021020586585601,1365044731868317484069351657248773435774829307583802884,63885019202873956660026973316566128379522938897436927100991923807944295094175683260140929200223687835512624754184,312791155337428345051089820090909427123660835997727492591691745072116188344205794797965524009176511154683771292331533,895967350459632627597447005752394033417220344693263698731486594304052718656914983302706270987453466783247,29938936276057447385418350557277718,106067228877151385419309299435674035805658289848732960367652376,13187390898037915621652021430735110625580733162976864342349043680719915982622414059559966772602516089541809532892960204591342004949209048985909702451,3149771913154080297664693814155249338045696428404557727337073284155251366523318081,100895417901870202278887758579229463765014501669296471971338832186538235764313901333897722574649012069,40888090232352581692427236532256144118097114881703965204338108035068584638835193626753607569582094002353527172967,1075146929833856964442953266234540208480899175209567165463978596814860413621044878718759416248508438654824,13651314859382160871163839946009368987567395395969057198888405323080827008128385904745874317389677,4991221952191477257376371647003923842541151718958003564982679203499621208054474271851618873006623393130327920,126335341539640237206505631289241874060642597947235956170381394535352321745362009152663409,6770976878199772750391839763764132339974962277961834272746547606211848294480267996034099881323246807351930740,55467842586212538371165132077124348384045352145326816568970359497729778467077236242579893913702656824095533019116,2046402193017340862122168595106909102524218094602545953013541839343148720875304215150362331560204844244829673007995037546569321787391]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 45757366150567630005285011478473441020012837867366807991118531872867932926509462780602881278349392458979607690434902947398951603191229467652780835521349609161321543452031010148076012121567498951349289498250163188163748735319676423321849831500304162800539505033593704607011454837505546336894161051701213515609165356493620622915519437258156783874664602799027842621359106099599192660196432955205520389853474682522407573284160663872946018673915175307810394932052274893695080816326840322056566056476488848161599465342225684135534375576695550999215331754838181456047873258363110875044509003881348490690332974455127620605602914493369631393564723312554460677258804080935258537113764722293228740440576841763806596750655247841904871452936087617528343055038291782812477163684817385438078507119966881698409649323535797843582384829078405869618409541236213992204314119295319312884335799998618899950599189793258765728122035089459234859796756985674741791855876528241990563073714089185507045622994044583705272445128198655833797069945142890880734642239540784184997022206575440387473382344792594745840481699341688389732684788612120605761291016632066629270686564254899019721837199478916767368554230925538043645218429719355608293381742346936516481280007395829304088755197833547275910404569960641294244376545536815650794018353764729585140860986951984141031947678632726822863724416502192135076547594782370419925494930977322218802163414333691108568458428300720948481713665639490698996554717266954964387054147697430457436776037699380971964294777074588192484997046802208834768084470789655377001871991354297628992425260845304735113264753049635072671626557240260810427614000686686344440747901797887640275865351950719063151133140450823409748706176404298906501878613199624523642290340093004908427119035680905705835466794048783140128085506089260331072263191713143398704683491315440134830137190781076438856980493543000010551881858092013917338136464714937399052838103371653424136928720702250827995792004717985838720158744645314228200888717807715852187269544199783661015405162805608549058532806440480700361128991701874168955473004406943077364653960952489792036780029628037501048726759912154011094146697492673663909990961902186209832679527037426762812403583776851555172871669990533868020781574644302457396850684258632715342519396297520688885047362354634487639799455723019599531033607323722157139794215328860464463500989146366468001877183014546184882571323118894371103850779816978749550147671562777013850104807529281437793983838418055669559154618282288189273539520858274738970516438788306856455962293779083984320898119216935159991315333678304286409417595886919310800909492584202552439877392293365033228462577170120968993130934215515094427507991757310198295079231248302575233643479059495126750103174764019873691264037813369731623379830502869169711247898222090)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [492563259969021465345438907113744412670706811314871077820686621143350083534460520272859516201086428774025058481975358,100895417901870202278969284352125709354504380791807671001632681234169056532771592477242100887205294591]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 506747542250860345794501036028861445718269597023475606005678597894454068123023599782394372065768713084430250131817653963071349291375980566766557427926468774075361766165697368368082191467805347554435229550183100972790304382152686444801548099020767632621004026293824595346611284202652812204143302421759738115692955216991159053416323980138017029380419603470872867046826307034983842173232809333469607004822786325244053626133421675665923806805144609838882533981751979453568875536054467254825799207379771935342923178437453356091581951093724380059967619923131336854842319497327808444448303871987453799901804219488904692963056725333301456972119845555059957140882499889498353011472539635800053019354318035881187728023396912132120703836569058097124109914775206356874422121832645370819801721687001603801758999098489108078798038518055657747553187836766236937461234579959573204444263607226671411638541081840401411190568876593565129982352332534100151340467969357672017537453938235139921363483363877880820785054155485239505620727544325001203628556196585033027932890427483144717977170782433241773955529768827170624660442436110806524086900350677754483352123773551996943770359338209856602502942303967182525073337703592702546653713597062566718968467179546140283558125581791290138933591000993587956747047781127228786831857464710394291315247674850079579193614815188120317165646252654471772957574285837212378553885853086800633078819447276236963233380145939994448350089391370746595679451427880912260838115202154697845387851293113498217615655721737504118262523489652673104509069056314007590125589734401799218234652939052284390116973750652250687829598575507382779794198400209174918308693393759310744318385494594502843625715392839041268702828126501439353565201418089306292710654612275538187398643803611518059488445651235136793474304505399505937374365001787828459440892472149528061557063503285477796616595734823372701066843719102013736869713322819870672280325745151547044249848351759433487641920175726899548173051164714276329748054675174838588525717607407612738728277215987547324815861311532944043946422218458642537082733512566704721908849296448515965113269083173843305689992149529710065884873252649642846492450760763079103449335849198493096291614058907757293379647893826339911503479771894067617392664143383317710874462451823295179593371666728168560445623653801056842468052809555465509898973534392986559888224700132120430505645146750452780880247097309386513821246631356146262708338296264868933373874936711258074539733354954090960574825007038610544998841801109203395393578327641741057345186411305467271012262408971658628986869777273005978893679688998340336088391186175942433955132825306999532322536613902004211240930660807976100619190869968339378877999280514420500559616647237416)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [12316335193099389926622040842191096651002746785802791988688822288395780732948474283923059958198784,24285221442318003968161941466256949714990002461287712752353811343704557744540060234250,895967350459632627597507854964788979907354170302113531001288329574830037904159146264013213968218365997604,7339764534965310485278783194367432402107280085641755513175152404915404377580934483462777557307359598414508669,895967350459632627595929251214370722156323292991396029225512838488042510350529936878195242562192469504939,29856964834787577506092983079449516,69453588510943373620190712387699294441202620962826843551353780281817839888449202856171909647461102512,1047162827177628525653618819139488326753870865278730270160554272471239947711151533200179835825,8478221264719593027267472991724160848125412972714087598837739326662982333619695385741572125602738,1034939118985498925412418230762471972273047260842639284316599344859447879473697628526477423539,8478221264719592923517761035088849748605810404929722162307833066249036954265700114651407968220084,1034939118378414896588123346087486059690333095327808445266672341187395811144281626222102950837,126335341658213149370605878025300715172774777823381659466475526496807920537427580131849142,126335341598927599681099985968432370848326569002507427317667557708605637525376057756201911,9247955383469784257010539413031944808610193529981805890663143890853430648303749363262907305561707127106548664,8478221253777267287620936570764074028466994211113705260658702961864689619474253859577934639117241,4660951425692861327158303347365145541233070311225912926413176858224746529136813749052128678643767903151829946,28098288363168882414382025449791247644866387375168553706368101864218068909659346242500479962234771427292974582897686631003067,1200572635395814000231741379135977961609313595713063149762860926421634201831276727710498065430699896320956,146827683122313452690710305348699512437431059718053925096192157915505967425973452673444812704488469437,144640432397530440766337803121581891072077890287160712659766387309096014426774076750221299527465415614,69453588510943372952316751291828536111609195340065850711065185937654175308374069396859878115528258495,75759287204082110081181060800793585542645810262662844196355962933285599432008611955591900381669672800820115125184,573444107586028821276325414537909103155823100086268799001534292746401355039692117880100650396084600943553,9761699073450826001526879109232264679398006896428028498561203705588371786331547768980835401314664532792161218,145460651419324070237977491456750999084085328823751662404480623400717154497454112237030261890012525507,38182514079275919992080821021615272273781311962563237505728330374564228516724274838750514158613319255719155971012,135618023157811458661170221115450005882756919222685274948969668453279263054023086707444862752055735237,9247959863779554453269172461034373233308954154494915144167956117314618941258248298581381679711603914166088646,16554934467505795803875300216352095454424468176539695376870862758172034751604522945263080384345031,4660951425692861327158303347365145541233070311225912926413176858224746529136813749052128678643767903151829960,5376637732640971327893625589670204888785987080484066773744041948155441699526130030206060246473632550214468240455015445449,568963797081648111225378826582659367826302527823496369864789411992783501951827034638525770947224672515018,8808056124937074318069916923525170684684649761204831506277237423557373283303930478525400263484110801196921803,45617703877839721618716106974818646276200773348467878793104771279841396356288578775043618661296835260461566958923324686709708,493794873331195909805338956724148836350041906021333949801746098049090420856801924957097410216436890186525543567045586,949721224271989566192170607164173700406454748601275312755718161932996296448251602236271488485690022409172,13384328711061119859140363366067397777411031504283366635261128189680604896542352035489532732355571,24942404487196181762227850224787790417851810635915641756351303954718627871395527764695076073633553219775009920001608120700848881988121599]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 33047162646535272870397848359667505225174737766897525592823311101558190016376410453121131159871679021871190112007596587658432731969157976269744349744489217236271568570624762403503244760006367768521942990523172456593174520274196945098823156231775041854534871247593968179996599243053006953070817950664665215966407907272519717419247440659591803309694571431035358287922097892366475116395791655792069244251937262371831196552368047353807860481362612337838170255878875030523019925932413049286327722724521161965000967381822195216281437010620837663258420161906098440727854864407107977385030347183722669267764012927519087666728512960537608451271123192237163014605415914527436013955464665759369234038105179744084281237276427430475697403373271232578600984715656477367330657219576457547224630708329402807933787546125823449242938455910621369404479201867991306987712203228558280380843866616022374489638142240067717060768337617035970722043201196851777714601249764950476129055544016843182962223962833346571845548419064002968757791111529951854186772024379161078331660215376812859784875567460020208801759411036255411682068316892405455818128675457165276227405048528024309474554727855896423740519449780926905584310884265885318419349877023467222674613086610654101245742165549059393300495911694914274485169653646058904677633111976232333479714366434576035256043399084271633398155319613220997708212131336398607613306325445294797651234998475571872887192100721562894398404893369651178431090266009195800460946755635771246516594646304201941716199269614106704837600995514738745097605843209269227394528547278876532616638041847778122415666405554058101240512204568371633177922688404821564969434857046278843273793123058414922963537025541706199565396490775521358350589469488661732121971946246979101251538900255482532339476551270170081958455417717271761031373258489134649072298146628912300338990047265260554289494590387664219902014091120727505679344122373464519260741732135957259571249900352967180898428755731518117550120337696881116893928077718294096014519422180241030743311649780799733737573443435318390315042826220255080296640507809159761510805752355193061372708749637197392057071592734803177993515080119016455237414190904653282587804211175957212150476949848198745870476791894352760498047162386832118174155490664408308642471052577546548688700858489150606945034156709309001122725501641897985586821745757533711041007920537680781048390831913046792399505371122564861548147154768851475755544073951392070416359995722712981915394524664890641945647818028597609050977471256619339178699704938783369337642482689478458274863675048456292877066334489995060411294821904719211381943336300412016192427438838189921883528595737742897123986441731631977460532139493646205573065498510719422424465649196141053995572005412218321040793338750220153533136436209549940077772758613414008867157000525053986041453088729575854953580612292309600691832167611566754263454898252938817811632693309804899510930697779466031502748557213)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [27748455837439738582453207720735905,26936159154215434277492537510376610,1034939118742665313881993686361083267664845125682628292788059183647506187377595367153995986083,1034939117892732813244148895040316993968100807273442270814504932960654370050150104323965695144,271182714410918124272408408377535509673,31402720902681332663149200564451572312216566609047910230966280537594687543694083697897310883184990229616129344621593267123371,40891873363220765341790477348549811,568963797081648124156329400754191558272120303256015309549972740580530455967350766683677330875981293008052,69453588510943374530801926088682974609358832164988410224464285630510474844506828057283643218258408629,4660951425692861433088650450978337245365209524274281899257552169798181224688485838836577278194515023493182646,568963797081648111225378826582659368001548763982262394592523017797581814433019139505858862432935284421815,568963797081648111225378826582659368001548763982262394592523017797581814433019145551816198141381403849912,8478221253777267398779531993247433423993998040074961560220928662373145654859813088744643349296314,69453588510943374470093525016322168570373724121161295680131423809148442141409035737388631465073423547,4697654129344748103903118190875617802933748250761959649862491698139635503305277220433536785201876092907009212,69453588510943374470234334529435535047539401409206861557354692242735082362314602671274368118798005437,69453588510943372952316751291828536133001558103303520081010781149605814956862303485835350187721209022,69453588510943372952316751291828536133001558103303514964863020683504376338117046686284716979829978305,69453588510943374530987201573535788115014059511945411672538576541518632338672248636354421468061349058,69453588510943372952316751291828536133001558103303514964863020683504376338117046686194640589236057283,308711156819524870240530945112889550022417832309075875284921336368967345410524960308545379874307377340132414066734224386209985732,568963797081648111225378826582659368001548763982262394592523017797581814433019145551816198136982015161541,568963797081648124156329400754191558272120303256137909193972940935620187843078735099825320034604278723782,568963797081648111225378826582659368001548763982262394592523017797581814433019139506891952163056177493191,568963797081648111225378826582659368001548763982262394592157865439267851042984484867913051280031950681288,38182514090475191950905861949240107210070434052994471332953590278561390745387630181188015024983263942208603141321,69453588510943374530942737411268658695971408253717041292689189313289432094768111662216659575519687882,69453588510943374470093525016322168570373724121188234078310707011737097058050453535674698238341002443,69453588510943374470093525016322168562145799403884771490953918535970184850605150355273678810620474573,2562385144975169901412458685893339441866778134296899014585683976958161227252456350414473026484211726294711192032066516174,8478221264718500142592347195507036471699180410159711721466980929340102043258942459097435189916879,69453588510943374530801926088682974609358832017853871062892512803361466507826429636695596185359070416,69453588600573953168116513654341771638729818888289168658928703263173596527044767395143084600260146385,1043088755224796516406650778991541206612529823533587390230559241186746904268055334845811897555,126335341539640238642068871421679141847071817300851789809901653905680096064151846939374819,522115065284854447754170767678501112523735772475528262948682586150159107380496854990239587594741631716512887247844584,27436385089939841069495949735930520771797412079801430554542202123888756868607667331460211442399306530061562293287181397112043,9247959863779554453269172461034373233087976945052784505122982339436315496595277625977075586795189901690254572,2297891170954205177217217213677,29856964829951874281743633144526062,8477339848496753085966150093787873603588867013723551149198832196097496433877692631171629151298360709386188015,8478221253777267346920055645687017572155392344664113504013463735915239635024219983830980159976690,7780116269236138489579614039868161401228992668522667227504128736073891382065003882217945422415094788816745717,16227730277170563867940606287983863,4337681937963655311062420779106164419001273344764186950116413781928036667881531396104257104889179073733233355755755943161,100622011561272325788519060591981453758427645672473248517253402181854801224117852551616384324555879674,69453588510943372952324165605588531192079679607398549745062662958190933983561886621723018778923611393,251173976610058264717549983155003387405533812846987192666970025880361287716235809880552844,949721771184803302398153255211089125753067379554565020355078592751554122716269085006185726355612169778574,126335341702689976618931165287813034644073165731727411313501804574247286307397550123103647,951960969014077732861443956443162685327573700211002336457251144062069783385856979584853030494309942670755,15421794634203095940945972291392044566853360060810258906063997848757841503691319915944,573444107586085864751475633498211642319666718329320096444840849948834698429521458566632453674965487695273,8544983082802383061592024120831468125453960530322208554850525265312285820969224181100805038912938,1034939118742665313881993538066566253508128275636409781290297549831876804558682585124210587051,69453588600573953168116515463814102734732671752097473105334498635061002453752094485836799023645832624,660794152530963185487397789518982890581997030879512611851963553089360360876857939873706589552242581419441,69453588510943374470175048979525119329453430603881103062115596087583006796056886192748896486028326322,350923655655844257118882007346565789107,29856964829951874227634466380625332,1034939118196289687943396808928918943463139836590976799464174038118224172274598702451225900497,63736804155040010324187247909602565293298049095525788430606113953617341878155801869890613255831056787394753836543]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 232224523708855487994613536947527233287931632957886558513962129515930364274531427745518059518079194581754952847252709539932927670343246093640121286941147235587756784592834638007994085887329735438376385293798515977592638266161950736504542359065640780264905307052358743815810599258229185875157573194740957724758689114025697284487535226174668219028641762661950982923147032301481872846401738599989893103426729203632708128062609599265346910180162413039799287434207716691242244332381554916194066192162258860731737155665459017537537122266117747020077752874393598575363292740507723611252926070727537391159277656715282724402727169758856851156398391828676479103924729530942144820923723067198427108177074331817390137107197927645368607835275844659244879837302867927296278342893239149272646419402990682395883373366319815637149662368384360516271083574260090912623596649875205122521811121931631307669424586795194643303746863733025121975402990368236645857521172651113450239147266466669342516435163473564872541101703144612703827856528238383414692472390493650354522813686360885088674458531670246378479635386098292645975886330931570158789804696684508389035232720327511611199072355925038959771661427117531971010692377026019245035631074608404826491337081151194597497352939721546447340783622822185903645863664413374970750311834436699696318297143994136322607881924741248373925268807948649392010881600242133410601784072190186455703199604179951725009717707108863952735704646577520771089602912351492349596859462430945894967033522748343093105867245253206895421045264049368991539665798069151860109172416323877749665577066949450242291157901294423217602793971774904368072348175480881991824512475370793094700342975720066060249934705450400723018627280870878267817686256366937750349025334281122755982984684900983637415451398477651907946596202248836667454388257570592212241585327381282249310743956621227458381696618563183817143810078508252270985652774977269402713591534438003017162723041484814026357572469564406410707326725543023497004033431695711859237948909699571301302947220009284835159119663574842842145993691940196561034421064530879693619989067216937970046751412593246789989772376091776065535398732057836583083007907495470379102332254053950581235998941991147151672171852961150256674830695410786322447764769140141546552971545734143454840353982555875764571717075286271368735848621503771684776804039167248051955293378170878187275588898652686795950222325030742334799041254453274743484742219685249777444095898432812471126941878280212395396327550636717809925876942348229474594257940345371235288997473033813082760724304931259545670359768008337820204842360928293200550455642108025950791947695734641805622336227133660832699646120851102400767536373115762573672824998434776287288462037400637098747339947657126980735043782579008058484575144205582839878308830255751142697169195428665733832555964677664820692965313592328835341815125368789865996391405700569015367163946619635825071546758525268587444461159261347312960670028793560658437482594891104714061638371139806885128869358114451488903854992583065513649447298765067164141)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1075147476746760331226419702482735812497423405521208867621009198697151677313755637951806854383885579564562,15421794621538114987732082779514772736002838686798992477308146422815247038255531669265,1677031148742571843706129690780564124743442,137805340644412554104144580532984671425387162252122511466982983962712696211438004843150250732488341437,40891873363221060489695656701376447,115932766634753409259133996827392565801138335596942927334135710726064746719871654992636356977877956548,8478221260739914251314054058358344884690060854717349204435452196329951913797439708912001902294986,1075202163688607704842519155703754088843078391139334973154256813121918796618191847240462076873631271598034,126335341539640235991676947909270049666971804912918034927236248394769143480331830823073748,126335341539640235991676947909270049666971804912918034927236248394769143480331830823073769,8478221253777267206099686250958942945693325115490323259888813124120774144733887077198582723491818,1034939117892732837669705286185993860251199194106326428057077792089816033445893224896636499948,408833996801671997748254903261992195156874671834717713576524581653170069628749977946420047696938942660116940551469037,126335341539640235991676947909270049666971804912918034927236248394769143480331830823073774,69453588510943373620175889190694185867545098558530909261363001444792944668802085253665331416813123567,8478221253777267206099686250958942945693325115490323616749736961447359548044105383042541441628144,38182514128552219666454447100138517462131359970533565950796732025609328382473892029832121652322587807580160112639]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 4839705495741208074144105642341727915538924834209313352066573579026512328876228556313789187243990790240392553309768168668424933561150720823165315534097895109584010224562424533553310754159797621504356888769385765298128695542290681451932781212902220322447857751882525582848572845437503974018004371974043550315846926366077135290708028174048521210949080015108642813779496460999132201313351831653534868237573697840963216740234195578276446024863810177175660166408534364201424995130623225733621995017815938348950762621777668284903353146469388468431354391556217819303657314173228348734949751104380121176925766383983119004418627499262797102413930317550505132814459583357499608477096301617376493016776393017893246540804685711935331412033200883042706402738502110686042225974736629546657848216224073055487774315800966500562807240223379521136124098523247150456493267337164865524456352639881903445848012004753275846537127529004054716839700067271276496360455749431057257014890123280407166327021147016558731790468794557064458445097576655390009140690257343414281780695427294725581529578683213010451506508214064548978548628375692752161118841906143276091490003090485073591790191253352530562768942446838155908772231900732409367043218512807422675010393480547236097791195057946510575966392649114730364781753794474662503580446529211377264905224037575580458159849620797061222028240650779415499158999657794603204537423929246155209895571648104682652727357122682623089708029970210838420034518583395419733088879611646870519170666762819183471156867807228140203193610768943479765582593969130399449437323903734713745198910160707356350179082934954859557102517875053877071371724898968369672626840078403221980594721869227484762861137796005396290500920247011595434765891668408703960094600559626339545856024596753594894914206922286758573149380994169043650119561506120482425357120620514550017018866645890296292819207788176924228623363349816917559917718702370516201977686808323327487867372407531259705214454077219149184358953151642896421161853023167104641786259267764064591196194668245500929149948471891277892835846994607855288512315613356810141795019491883912220037009598431207226269498517180500322756716253209139688385308283634960814141515031398221148392441846252056979611468187543359513650968883163452290774574083995569885109625409221665107499525560652328179390885005233064795384152854905940367592668838112614654301833449511469079066606248304291085163097979280510337512931007986395084021121046724687148722289775314967579023806880127956180537667908238475672422658874472884543827560757758391396404264961504413837174030037752607228991019059297355296120757243758126670553953857704863074443617696184868565005494914102329237191435246617209091936475586008374801461647909719600817927068306806603609633406329780142743087404404010183000244204441673636078466029560356603691951144236667772852)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [69453588510943372952316751291828536133001558103303514964907594945993873832155657415993188248874760229,16821932846996395246220933685932422581573585874260001642980545115968363314721662200259558122829885,126335341702682739613353833025599061457510122737486581939460202038994820208397055552501835,126335341539640238973352696067626203643940098690149011527554884569858650711953009681741904,126335341702677311638207110944971937810496984838593066907798964450412938579021495021975635,1021393056021610034744166594389979676674026971900567105012752555761032921289119920206408943701203016071260,1021393056021610034744166594379124168308028578579607328161343417653478036707862654730657419455811008182367,16821940996632391858429655876300353390258031054410504377261000694277455308714984254347127921162340,15421794621538114745077752430330816604622067365272053013096393619261812165584336566380,15421794621538114745077752430330816609737501523685825556665587007599483484775796291808,15421794621538114745077752430330816604622067365280694861050679108389365914623277119726,8478221264221176906181655927654487690775612879833238570658457684708299450712634404904813816035672,8478221253777267280208432614235641082332248817691344410077371006590738333649248847600160103053758,8478221253777267280208432614235641082332248817691344410077371006590738333649248739509370999650811,1292693544441257344975384384068692609606160265552923247051056272227920451151230167879241312822436264905901216416284964377842125666315107867671039]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 8575716851313462037864220139242718965703424072366460089873425464593845009254446090787484878365862259392999794800615192523842745184869312876886918606162440748354255205709619388521575024109264011658600226639983863137268411755383507022266281848959012179747247689458627521227846974679773514692376195960432116201608578419988653324635111382979240937657754113635164509109161774225635401996999327469036477096794566704710259577390196837874796040547734983083810673992944295743314197615536480465904679620823928585092502165498552772895443792809458963574589561586154158205791522148829361427324119514348842027131306477086705476794272142041999824121891842026166863687609824398406353766443181770044339860460476893053714476182170713655943819976901397906825685649327531431686030581963650930342290104593090365088803718420793710613458404222635775402633189784615761568249587138041394471660343762272446463593586153799527098549004365975083845369425254443726755171014428816370899045034510024439691300998983746457505743320155578041729285077150867175402225008580441230823749612301849588077952063558770867499545352760799585199254845040560669790617563994993673761813262896908298636775054462831961403603854449581486492339754027432648947829077898256631839962156769690946181503855711036875624124015975137242222112570840728247022824150426370982801812871304628553906164739059137001844744175182843902198909750864934120795122839532119647635074106592585616166240781010493510364630943636883427487221661341203017082078266601651150821786370765512711690727571792637354103924061633936982085801590163829959404186900642775265184140010064565328983184430606519272118890086126650165865524515503792927584520831662613792681285643103956706967588000879162009790576741052930499956366962812215161622036340764261042079387960960925263711806230061320931227954427589294619451525940898171158386382644796143103908949719497377458008584012704771411525468693023628739873904047007595836919538427176655838989316792498343210696061388686594371362745263083708921833315914158420625185402286922093604616106952418909651429500820204549011734680437134194565480475955212161925857723950837363793310704779867756349781928674450379652431505034383291616553623719611448829437286598744100360205408769340162986909086696860974599003841970871936891929083050265333763063867991847509077394405347909042879846909581998016150419914508198188531655626477354242413336244834015036213994243502250586047885352088902016301863751508660601699351598543532642904781848567831377554612407881901765160634620999190531934609358012829418112596717637867563022187279711506477913418090886093715265728791768161854093409434153909299232372888121240931619795984077075356535037160420991883043385626635391540587282080520514356360680899928891943595543188477293238251264714440800155572340613979934483019779045152992613248104449938481417143175728601566127127327302518018845320539348160128767640729408485532195584611421214530165837407200016686109076183150013503316362708052725032912353617863178630934365663737984406222685766340641701104758780084267925240361996739599393888450193379252365191588804004350918593179112578996)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1882543288761976897592499075968117261306404707674811119201487894042009814081583671]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 56 s21 14848 (Replay.Compact.unpack 56 14848 2198034723866178879871012272225810705165479271797942910103278397060358813184050387296134485191169665779543611478187091326814558669135660732944617655290297645814423259521338231950781924188571134662692843069068437449240836373427756500150182394881539639984336644583552988390440055833828171037804300)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634391880183494429748152195695234651070819870744070565658632 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))) 14903
  rw [show get s22 14903 = 32566525367594646634391880183494429748152195695234651070819870744070565658632 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634391880183494429748152195695234651070819870744070565658632)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b36 : f 36 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634391880183494429748152195695234651070819870744070565658632 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634391880183494429748152195695234651070819870744070565658632 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=64 ∨ z.val=72 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b49,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
    exact eq.mpr (j8.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
