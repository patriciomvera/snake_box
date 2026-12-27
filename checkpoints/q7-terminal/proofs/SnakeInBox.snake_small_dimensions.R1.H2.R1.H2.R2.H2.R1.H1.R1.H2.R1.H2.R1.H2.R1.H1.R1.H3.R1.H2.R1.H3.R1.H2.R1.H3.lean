import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (leaf 4276485) (.fork (leaf 4309253) (leaf 4342021))) (.fork (leaf 8246941245443) (.fork (leaf 39033266823171) (leaf 12645390409731))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4374791) (leaf 13745036271623))) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (.fork (leaf 18143619719177) (leaf 44535120011273)))) (.fork (.fork (leaf 48933166587913) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 61028197326863))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292879) (leaf 4342031)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 79717881618449)))) (.fork (.fork (leaf 79720029102097) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 24, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46732801122309) (leaf 31339638366229)))) (.fork (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 31339772583959) (leaf 65426780774423)))) (.fork (.fork (leaf 4260119) (leaf 4325655)) (.fork (leaf 18143619768341) (.fork (leaf 48930482233365) (leaf 693292364427837485998026162184))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)))) (.fork (.fork (leaf 693273020434023940974270644232) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374809) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565))) (.fork (leaf 51129505521691) (.fork (leaf 51129237069845) (leaf 18144022454287))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 18144022437905) (.fork (leaf 18143888220177) (leaf 53328528744465)))) (.fork (.fork (leaf 713101823203226734181224775696) (.fork (leaf 4374817) (leaf 54428443107331))) (.fork (leaf 29140078338053) (.fork (leaf 30239724199943) (leaf 56628540203047))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246)) (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037453) (leaf 96214716899343)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (leaf 747749031476021552104815771662) (.fork (leaf 4210991) (leaf 4260143))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 4374831) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 62125695672337) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (leaf 98410250559539) (.fork (leaf 31339772813363) (leaf 99513654485043))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 4243765))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 30239992635415) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 767577834835412069279418597398) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902))) (.fork (leaf 66528439902263) (.fork (leaf 4210999) (leaf 4358455))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 66524279136281) (.fork (leaf 66524279119897) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (.fork (leaf 34638307647519) (leaf 69823216672815))) (.fork (leaf 69823216607263) (.fork (leaf 4399639) (leaf 54430456635395))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4342085))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 44535523123271) (leaf 4211015))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 57729796874309) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 66527500640329))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))) (.fork (leaf 52232104501263) (.fork (leaf 61028197523471) (leaf 827006209981051255051862458382))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 69826438225999)))) (.fork (.fork (leaf 4211023) (.fork (leaf 62127843434569) (leaf 44535523123217))) (.fork (leaf 62127843434513) (.fork (leaf 62128917192777) (leaf 62127843385361))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114906549067849) (leaf 62128917192721)) (.fork (leaf 63228026200147) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 4211027) (leaf 4243795)) (.fork (leaf 51132995510293) (.fork (leaf 117105840791621) (leaf 841863304062557166928214392852))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 57] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4342101) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758))) (.fork (leaf 846786653651262990050518417430) (.fork (leaf 4211031) (leaf 48934106603593))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 11] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526426767385) (leaf 51133398278171))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 68725718605909) (.fork (leaf 68725718556701) (leaf 861672762837928402911926779932))) (.fork (leaf 861672761804897222335639683100) (.fork (leaf 4342109) (leaf 4391261))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69825498701903) (leaf 69825364451415)) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 69825364353055)))) (.fork (.fork (leaf 866625126424957557949212508190) (.fork (leaf 4211039) (leaf 4366867))) (.fork (leaf 124801751228515) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 15, 111] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 56631493189671) (leaf 66528037642343))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129454243913) (leaf 66527500755017)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66527500738633)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 70926621089897) (leaf 67627415068771))) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 62129722662957))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324271))) (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023743087) (leaf 70926084202605)) (.fork (leaf 70926084202601) (.fork (leaf 62129856913489) (leaf 70926084186193)))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))) (.fork (leaf 67627817787491) (.fork (leaf 67627683438675) (leaf 68727597867123))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 64329148440629) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 921101138278652443468940214356))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889590901) (leaf 4227445)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377399) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975260727) (leaf 65428660084791))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 70927023808631) (leaf 66528306077785)))) (.fork (.fork (leaf 66528306077753) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 137997098901611)))) (.fork (.fork (leaf 69827243696219) (.fork (leaf 137997233119347) (leaf 69827243630683))) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 4325759))) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023808625))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926889590897) (.fork (leaf 70926621089889) (leaf 80823031193603)))) (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971))) (.fork (leaf 78624276406403) (.fork (leaf 91818415939715) (leaf 91818818592899))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110512261111941) (leaf 110512261177481)))) (.fork (.fork (leaf 970605442699177659059233914888) (.fork (leaf 128106594902153) (leaf 4424073))) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 114912857825423) (.fork (leaf 131405532487823) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999))) (.fork (leaf 114909770817553) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))) (.fork (.fork (leaf 123709085196433) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493))) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 1015176725534081272640691126410))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 121506840682651))) (.fork (leaf 121506572230805) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105014166282395) (leaf 105014032031887)) (.fork (leaf 122608365592731) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 123708011454497) (.fork (leaf 141302345244833) (leaf 124805644050563))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [96, 112, 16] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 4407719))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4506023) (.fork (leaf 128104447402121) (leaf 128104447385737)))) (.fork (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4571563))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 4571565))) (.fork (leaf 105015105904807) (.fork (leaf 105015105872015) (leaf 131404458746023))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015105871919) (leaf 131404458745999)) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 133602810945587))) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4407731) (leaf 4571571))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 121, 25] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136901614280873))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136902151184553) (leaf 105016045559963)) (.fork (leaf 105015911276699) (.fork (leaf 105015911211163) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 139100906021037))) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 95, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405487) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))) (.fork (leaf 4522431) (.fork (leaf 4555199) (leaf 4571583))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691421881) (leaf 106115691421857)) (.fork (leaf 141300197744829) (.fork (leaf 106115691389089) (leaf 106115557171361)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 117111747322053))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125907840344261) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837)))) (.fork (.fork (leaf 134705544077509) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4538821) (leaf 4587973))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 106, 114, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 4506055)) (.fork (leaf 4587975) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755))) (.fork (leaf 4440523) (.fork (leaf 4506059) (leaf 4538827))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587979) (leaf 130306960629963)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (leaf 123709890896077) (.fork (leaf 4424141) (leaf 4440525))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 4407759)))) (.fork (.fork (leaf 4506063) (.fork (leaf 123709085573325) (leaf 132505178595533))) (.fork (leaf 114912858316945) (.fork (leaf 132506252353743) (leaf 123709085573265))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132506252353681) (leaf 120410953392339))) (.fork (leaf 134704738771141) (.fork (leaf 134704738771093) (leaf 1158785629363652716748094996564))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 123709890961621) (leaf 136905641107669)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 135804653068499))) (.fork (leaf 1163737994057491022557568614550) (.fork (leaf 123710025179351) (leaf 136905775325399))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (.fork (leaf 136904298930389) (leaf 136904298930377)))) (.fork (.fork (leaf 1168690358493065901385463300184) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 4538841) (leaf 122610379350171))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 123709890978005) (.fork (leaf 123709890977997) (leaf 121510733455565))) (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 139103322218709))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103053717709) (.fork (leaf 139103053717661) (leaf 123710025195735)))) (.fork (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))) (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025212065) (leaf 123710025179297)) (.fork (leaf 123710025113761) (.fork (leaf 123709890961569) (leaf 123709890896033)))) (.fork (.fork (leaf 123709622460577) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 127008962797667) (leaf 129207986053219))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 133606166782051) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134705812644067) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4440549) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567))) (.fork (leaf 135805190037671) (.fork (leaf 132506789404841) (leaf 136904835915945))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520)))) (.fork (.fork (leaf 4473321) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 130307900154029))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 131407411798191))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4588015)))) (.fork (.fork (leaf 132507192074449) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 138005287166179))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805995344083) (leaf 135805995344051)) (.fork (leaf 138005018599603) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483601589))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (leaf 1238016210652010589123188785268)) (.fork (leaf 1238015001726190974494014079092) (.fork (leaf 1238016210762704572061983604852) (leaf 141304224751861))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 4522485) (.fork (leaf 4588021) (leaf 136905775538391)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 1242968575345848894931856703606) (leaf 4407799))) (.fork (leaf 4473335) (.fork (leaf 4588023) (leaf 136905641238745))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641238713) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 139105067229371) (leaf 139105067229307)))) (.fork (.fork (leaf 139105067163867) (.fork (leaf 139105067163771) (leaf 139105067032699))) (.fork (leaf 139105066770555) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (leaf 4555261) (leaf 4588029)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))) (.fork (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))) (.fork (leaf 1400875) (.fork (leaf 1515577) (leaf 1548349))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1564735) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209))) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1794139))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841)))) (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473)))) (.fork (.fork (leaf 137998441078801) (.fork (leaf 98418035154991) (leaf 99517546799151))) (.fork (leaf 117110135758901) (.fork (leaf 138003138699351) (leaf 9663807499))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138723) (.fork (leaf 11677319179) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 12885426187))) (.fork (leaf 12886040640) (.fork (leaf 1138755) (leaf 13690830859))))) :=
  ⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩,⟨(jointC h 4 1 16 0 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 26 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩,⟨(jointC h 4 1 31 0 (by decide)),⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13691347020) (leaf 13825564750)) (.fork (leaf 14228217940) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547))) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 10939924496))))) :=
  ⟨⟨⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 1 41 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 59 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 13087408144) (leaf 112159850332176)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056))) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 1204259))))) :=
  ⟨⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩,⟨(jointC h 7 0 59 0 (by decide)),⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1335443) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13691412556))) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206))))) :=
  ⟨⟨⟨(jointC h 8 1 16 1 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 32 0 (by decide)),⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩,⟨(jointC h 8 1 38 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 11677319203) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12885426211))) (.fork (leaf 12886237248) (.fork (leaf 1597475) (leaf 1335363))))) :=
  ⟨⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 26 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 32 1 (by decide)),(jointC h 16 1 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 16912449571))))) :=
  ⟨⟨⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 41 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩,⟨(jointC h 16 0 59 0 (by decide)),⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246)))) (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))))) :=
  ⟨⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 131953475846196))) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 105565330604086))))) :=
  ⟨⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩,⟨(jointC h 25 0 59 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 131953610063926) (leaf 136351656640566))) (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 13087801408))))) :=
  ⟨⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 42 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩,⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576)))) (.fork (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) :=
  ⟨⟨⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 59 0 (by decide)),⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩,⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 113263388508236) (leaf 116561923440716))))) :=
  ⟨⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117661435084876) (leaf 131955086458956)) (.fork (leaf 136353133035596) (.fork (leaf 138552156323916) (leaf 116562057658446)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 136353267253326))) (.fork (leaf 138552290541646) (.fork (leaf 131955623329876) (leaf 136353669906516))))) :=
  ⟨⟨⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩,⟨(jointC h 37 0 59 0 (by decide)),⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩,⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236427))) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2302091))))) :=
  ⟨⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(jointC h 42 0 59 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 55 0 61 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 1 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2482187) (leaf 2695179)) (.fork (leaf 2695307) (.fork (leaf 3022859) (leaf 3022987)))) (.fork (.fork (leaf 3088395) (.fork (leaf 3285003) (leaf 3285131))) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3514507))))) :=
  ⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 1 35 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3940363)))) (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4169739))))) :=
  ⟨⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4169867) (leaf 18858770448)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 28522446864)))) (.fork (.fork (leaf 29327753232) (.fork (leaf 30133059600) (leaf 30938365968))) (.fork (leaf 33354285072) (.fork (leaf 33891155984) (leaf 34159591440))))) :=
  ⟨⟨⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 25 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩,⟨(endpointC h 7 0 55 1 (by decide)),⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2482323) (.fork (leaf 2531475) (leaf 2695315)))) (.fork (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299))) (.fork (leaf 3137683) (.fork (leaf 3285139) (leaf 3481747))))) :=
  ⟨⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩,⟨(endpointC h 8 1 22 0 (by decide)),⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 55 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩,⟨(endpointC h 8 1 62 0 (by decide)),⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579)))) (.fork (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4137107))) (.fork (leaf 4169875) (.fork (leaf 2236451) (leaf 2236579))))) :=
  ⟨⟨⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩,⟨(endpointC h 8 1 61 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2301987) (leaf 2302115)) (.fork (leaf 2482211) (.fork (leaf 2695203) (leaf 2695331)))) (.fork (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3285027))) (.fork (leaf 3285155) (.fork (leaf 3481635) (leaf 3481763))))) :=
  ⟨⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 1 11 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3514531) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 3940387) (.fork (leaf 3940515) (leaf 4071459))) (.fork (leaf 4071587) (.fork (leaf 4169763) (leaf 4169891))))) :=
  ⟨⟨⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 47 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 0 61 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 22080241710) (.fork (leaf 24764596270) (leaf 25301467182)))) (.fork (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 30938611758))) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 34159837230))))) :=
  ⟨⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 25 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩,⟨(endpointC h 22 0 47 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322194484) (leaf 22080290868)) (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 25704169524)))) (.fork (.fork (leaf 26912129076) (.fork (leaf 28522741812) (leaf 30133354548))) (.fork (leaf 30938660916) (.fork (leaf 32280838196) (leaf 33354580020))))) :=
  ⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩,⟨(endpointC h 25 0 37 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34159886388) (leaf 18322210870)) (.fork (leaf 18859081782) (.fork (leaf 20738129974) (leaf 22080307254)))) (.fork (.fork (leaf 22885613622) (leaf 24764661814)) (.fork (leaf 25301532726) (.fork (leaf 26912145462) (leaf 28522758198))))) :=
  ⟨⟨⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 11 0 (by decide)),⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 41 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩,⟨(endpointC h 26 0 59 0 (by decide)),⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328064566) (leaf 30133370934)) (.fork (leaf 30938677302) (.fork (leaf 31072895030) (leaf 32280854582)))) (.fork (.fork (leaf 33354596406) (.fork (leaf 34159902774) (leaf 18322292800))) (.fork (leaf 18859163712) (.fork (leaf 20335558720) (leaf 20738211904))))) :=
  ⟨⟨⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 37 1 (by decide)),⟨(endpointC h 26 0 38 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩,⟨(endpointC h 31 0 11 0 (by decide)),⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080389184) (leaf 22483042368)) (.fork (leaf 22885695552) (.fork (leaf 23019913280) (leaf 24764743744)))) (.fork (.fork (leaf 25301614656) (.fork (leaf 26912227392) (leaf 28791275584))) (.fork (leaf 29328146496) (.fork (leaf 30133452864) (leaf 30938759232))))) :=
  ⟨⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩,⟨(endpointC h 31 0 41 0 (by decide)),⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 21 1 (by decide))⟩⟩,⟨(endpointC h 31 0 25 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 33891549248) (.fork (leaf 34159984704) (leaf 2236483)))) (.fork (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2302147))) (.fork (leaf 2482243) (.fork (leaf 2695235) (leaf 2695363))))) :=
  ⟨⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 59 1 (by decide)),⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 1 11 0 (by decide))⟩⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2744387) (leaf 2793539)) (.fork (leaf 2809923) (.fork (leaf 3022915) (leaf 3023043)))) (.fork (.fork (leaf 3088451) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3481667) (leaf 3481795))))) :=
  ⟨⟨⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩,⟨(endpointC h 32 0 42 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3940419)))) (.fork (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619))) (.fork (leaf 4137155) (.fork (leaf 4169795) (leaf 4169923))))) :=
  ⟨⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩,⟨(endpointC h 32 1 59 1 (by decide)),⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322391116) (leaf 18859262028)) (.fork (leaf 20335657036) (.fork (leaf 20738310220) (leaf 24764842060)))) (.fork (.fork (leaf 25301712972) (.fork (leaf 28522938444) (leaf 29328244812))) (.fork (leaf 30133551180) (.fork (leaf 32281034828) (leaf 33354776652))))) :=
  ⟨⟨⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 11 0 (by decide))⟩,⟨(endpointC h 37 0 22 0 (by decide)),⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 59 0 (by decide)),⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩,⟨(endpointC h 37 0 31 1 (by decide)),⟨(endpointC h 37 0 47 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18322407502) (.fork (leaf 18859278414) (leaf 22080503886)))) (.fork (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 25704382542))) (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 29328261198))))) :=
  ⟨⟨⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 62 0 (by decide))⟩⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 32281051214) (.fork (leaf 33354793038) (leaf 34160099406)))) (.fork (.fork (leaf 18322456660) (leaf 22080553044)) (.fork (leaf 22483206228) (.fork (leaf 24764907604) (leaf 25301778516))))) :=
  ⟨⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 47 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩,⟨(endpointC h 41 0 38 0 (by decide)),⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 32281100372)))) (.fork (.fork (leaf 33354842196) (.fork (leaf 34160148564) (leaf 18322473046))) (.fork (leaf 18859343958) (.fork (leaf 22080569430) (leaf 24764923990))))) :=
  ⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 41 0 61 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩,⟨(endpointC h 42 0 11 0 (by decide)),⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301794902) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 30133633110) (leaf 30938939478)))) (.fork (.fork (leaf 33354858582) (.fork (leaf 34160164950) (leaf 18322686064))) (.fork (leaf 18859556976) (.fork (leaf 20335951984) (leaf 20738605168))))) :=
  ⟨⟨⟨(endpointC h 42 0 59 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 19 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩,⟨(endpointC h 55 0 11 0 (by decide)),⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080782448) (leaf 23020306544)) (.fork (leaf 25302007920) (.fork (leaf 25570443376) (leaf 25704661104)))) (.fork (.fork (leaf 26912620656) (.fork (leaf 28523233392) (leaf 28791668848))) (.fork (leaf 29328539760) (.fork (leaf 30133846128) (leaf 30939152496))))) :=
  ⟨⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩,⟨(endpointC h 55 0 59 0 (by decide)),⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 21 1 (by decide))⟩⟩,⟨(endpointC h 55 0 25 1 (by decide)),⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32281329776) (leaf 33891942512)) (.fork (leaf 34160377968) (.fork (leaf 18322751608) (leaf 18859622520)))) (.fork (.fork (leaf 20336017528) (.fork (leaf 20738670712) (leaf 20872888440))) (.fork (leaf 22080847992) (.fork (leaf 23020372088) (leaf 24765202552))))) :=
  ⟨⟨⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩,⟨(endpointC h 55 0 61 1 (by decide)),⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 22 0 (by decide)),⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 26 0 (by decide))⟩⟩,⟨(endpointC h 59 0 35 0 (by decide)),⟨(endpointC h 59 0 42 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570508920) (leaf 26912686200)) (.fork (leaf 28523298936) (.fork (leaf 28791734392) (leaf 29328605304)))) (.fork (.fork (leaf 30133911672) (.fork (leaf 30939218040) (leaf 32281395320))) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 17651695740))))) :=
  ⟨⟨⟨(endpointC h 59 0 61 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 19 1 (by decide)),⟨(endpointC h 59 0 21 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 31 1 (by decide)),⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩,⟨(endpointC h 59 0 55 1 (by decide)),⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 2 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 20336050300) (.fork (leaf 20738703484) (leaf 20872921212)))) (.fork (.fork (leaf 22080880764) (.fork (leaf 22886187132) (leaf 23020404860))) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 25704759420))))) :=
  ⟨⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 0 (by decide)),⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩⟩,⟨(endpointC h 61 0 55 0 (by decide)),⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912718972) (leaf 28523331708)) (.fork (leaf 28791767164) (.fork (leaf 29328638076) (leaf 30133944444)))) (.fork (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(endpointC h 61 0 21 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 37 1 (by decide)),⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (leaf 4276485) (.fork (leaf 4309253) (leaf 4342021))) (.fork (leaf 8246941245443) (.fork (leaf 39033266823171) (leaf 12645390409731)))))) (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4374791) (leaf 13745036271623))) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (.fork (leaf 18143619719177) (leaf 44535120011273)))) (.fork (.fork (leaf 48933166587913) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 61028197326863))))) (.fork (.fork (.fork (leaf 4292879) (leaf 4342031)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 79717881618449)))) (.fork (.fork (leaf 79720029102097) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))))) (.fork (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46732801122309) (leaf 31339638366229)))) (.fork (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 31339772583959) (leaf 65426780774423)))) (.fork (.fork (leaf 4260119) (leaf 4325655)) (.fork (leaf 18143619768341) (.fork (leaf 48930482233365) (leaf 693292364427837485998026162184))))) (.fork (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)))) (.fork (.fork (leaf 693273020434023940974270644232) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))))) (.fork (.fork (.fork (.fork (leaf 4374809) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565))) (.fork (leaf 51129505521691) (.fork (leaf 51129237069845) (leaf 18144022454287))))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 18144022437905) (.fork (leaf 18143888220177) (leaf 53328528744465)))) (.fork (.fork (leaf 713101823203226734181224775696) (.fork (leaf 4374817) (leaf 54428443107331))) (.fork (leaf 29140078338053) (.fork (leaf 30239724199943) (leaf 56628540203047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246)) (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))))) (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 96214716899343)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (leaf 747749031476021552104815771662) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 4374831) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 62125695672337) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (leaf 98410250559539) (.fork (leaf 31339772813363) (leaf 99513654485043))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 30239992635415) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 767577834835412069279418597398) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902))) (.fork (leaf 66528439902263) (.fork (leaf 4210999) (leaf 4358455)))))) (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 66524279136281) (.fork (leaf 66524279119897) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (.fork (leaf 34638307647519) (leaf 69823216672815))) (.fork (leaf 69823216607263) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4342085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 44535523123271) (leaf 4211015))))) (.fork (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 57729796874309) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 66527500640329)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))) (.fork (leaf 52232104501263) (.fork (leaf 61028197523471) (leaf 827006209981051255051862458382))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 69826438225999)))) (.fork (.fork (leaf 4211023) (.fork (leaf 62127843434569) (leaf 44535523123217))) (.fork (leaf 62127843434513) (.fork (leaf 62128917192777) (leaf 62127843385361)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114906549067849) (leaf 62128917192721)) (.fork (leaf 63228026200147) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746)))) (.fork (.fork (leaf 4211027) (leaf 4243795)) (.fork (leaf 51132995510293) (.fork (leaf 117105840791621) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4342101) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758))) (.fork (leaf 846786653651262990050518417430) (.fork (leaf 4211031) (leaf 48934106603593)))))) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526426767385) (leaf 51133398278171))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 68725718605909) (.fork (leaf 68725718556701) (leaf 861672762837928402911926779932))) (.fork (leaf 861672761804897222335639683100) (.fork (leaf 4342109) (leaf 4391261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825498701903) (leaf 69825364451415)) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 69825364353055)))) (.fork (.fork (leaf 866625126424957557949212508190) (.fork (leaf 4211039) (leaf 4366867))) (.fork (leaf 124801751228515) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 56631493189671) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 66527500755017)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66527500738633)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 70926621089897) (leaf 67627415068771))) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324271))) (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023743087) (leaf 70926084202605)) (.fork (leaf 70926084202601) (.fork (leaf 62129856913489) (leaf 70926084186193)))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))) (.fork (leaf 67627817787491) (.fork (leaf 67627683438675) (leaf 68727597867123)))))) (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 64329148440629) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 921101138278652443468940214356))))) (.fork (.fork (.fork (leaf 70926889590901) (leaf 4227445)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377399) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975260727) (leaf 65428660084791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 70927023808631) (leaf 66528306077785)))) (.fork (.fork (leaf 66528306077753) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499)))))) (.fork (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 137997098901611)))) (.fork (.fork (leaf 69827243696219) (.fork (leaf 137997233119347) (leaf 69827243630683))) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291))))) (.fork (.fork (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 4325759))) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023808625)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926889590897) (.fork (leaf 70926621089889) (leaf 80823031193603)))) (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971))) (.fork (leaf 78624276406403) (.fork (leaf 91818415939715) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110512261111941) (leaf 110512261177481)))) (.fork (.fork (leaf 970605442699177659059233914888) (.fork (leaf 128106594902153) (leaf 4424073))) (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 114912857825423) (.fork (leaf 131405532487823) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999))) (.fork (leaf 114909770817553) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))) (.fork (.fork (leaf 123709085196433) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))))) (.fork (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493))) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 121506840682651))) (.fork (leaf 121506572230805) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 105014032031887)) (.fork (leaf 122608365592731) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 123708011454497) (.fork (leaf 141302345244833) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4506023) (.fork (leaf 128104447402121) (leaf 128104447385737)))) (.fork (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))))) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4571563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 4571565))) (.fork (leaf 105015105904807) (.fork (leaf 105015105872015) (leaf 131404458746023)))))) (.fork (.fork (.fork (.fork (leaf 105015105871919) (leaf 131404458745999)) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 133602810945587))) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4407731) (leaf 4571571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136901614280873))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 105016045559963)) (.fork (leaf 105015911276699) (.fork (leaf 105015911211163) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 106115557187757) (leaf 139100906021037))) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405487) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))) (.fork (leaf 4522431) (.fork (leaf 4555199) (leaf 4571583))))) (.fork (.fork (.fork (leaf 106115691421881) (leaf 106115691421857)) (.fork (leaf 141300197744829) (.fork (leaf 106115691389089) (leaf 106115557171361)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837)))) (.fork (.fork (leaf 134705544077509) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4538821) (leaf 4587973)))))) (.fork (.fork (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 4506055)) (.fork (leaf 4587975) (.fork (leaf 120410416455883) (leaf 129206509478091)))) (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755))) (.fork (leaf 4440523) (.fork (leaf 4506059) (leaf 4538827))))) (.fork (.fork (.fork (leaf 4587979) (leaf 130306960629963)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (leaf 123709890896077) (.fork (leaf 4424141) (leaf 4440525))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 4407759)))) (.fork (.fork (leaf 4506063) (.fork (leaf 123709085573325) (leaf 132505178595533))) (.fork (leaf 114912858316945) (.fork (leaf 132506252353743) (leaf 123709085573265)))))) (.fork (.fork (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132506252353681) (leaf 120410953392339))) (.fork (leaf 134704738771141) (.fork (leaf 134704738771093) (leaf 1158785629363652716748094996564))))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 123709890961621) (leaf 136905641107669)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 135804653068499))) (.fork (leaf 1163737994057491022557568614550) (.fork (leaf 123710025179351) (leaf 136905775325399))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (.fork (leaf 136904298930389) (leaf 136904298930377)))) (.fork (.fork (leaf 1168690358493065901385463300184) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 4538841) (leaf 122610379350171))))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 123709890978005) (.fork (leaf 123709890977997) (leaf 121510733455565))) (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 139103322218709)))))) (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103053717709) (.fork (leaf 139103053717661) (leaf 123710025195735)))) (.fork (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))) (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))) (.fork (.fork (.fork (leaf 123710025212065) (leaf 123710025179297)) (.fork (leaf 123710025113761) (.fork (leaf 123709890961569) (leaf 123709890896033)))) (.fork (.fork (leaf 123709622460577) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 127008962797667) (leaf 129207986053219))))) (.fork (.fork (.fork (leaf 133606166782051) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 133606435217507) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4440549) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567))) (.fork (leaf 135805190037671) (.fork (leaf 132506789404841) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520)))) (.fork (.fork (leaf 4473321) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 130307900154029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 131407411798191))))) (.fork (.fork (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4588015)))) (.fork (.fork (leaf 132507192074449) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))))) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 135805995344083) (leaf 135805995344051)) (.fork (leaf 138005018599603) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483601589))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (leaf 1238016210652010589123188785268)) (.fork (leaf 1238015001726190974494014079092) (.fork (leaf 1238016210762704572061983604852) (leaf 141304224751861))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 4522485) (.fork (leaf 4588021) (leaf 136905775538391)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 1242968575345848894931856703606) (leaf 4407799))) (.fork (leaf 4473335) (.fork (leaf 4588023) (leaf 136905641238745)))))) (.fork (.fork (.fork (.fork (leaf 136905641238713) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 139105067229371) (leaf 139105067229307)))) (.fork (.fork (leaf 139105067163867) (.fork (leaf 139105067163771) (leaf 139105067032699))) (.fork (leaf 139105066770555) (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (leaf 4555261) (leaf 4588029)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))) (.fork (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))) (.fork (leaf 1400875) (.fork (leaf 1515577) (leaf 1548349))))) (.fork (.fork (.fork (leaf 1564735) (leaf 1597507)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209))) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1794139)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841)))) (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2105473)))) (.fork (.fork (leaf 137998441078801) (.fork (leaf 98418035154991) (leaf 99517546799151))) (.fork (leaf 117110135758901) (.fork (leaf 138003138699351) (leaf 9663807499)))))) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138723) (.fork (leaf 11677319179) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 12885426187))) (.fork (leaf 12886040640) (.fork (leaf 1138755) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 13825564750)) (.fork (leaf 14228217940) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547))) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 10939924496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 13087408144) (leaf 112159850332176)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056))) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13691412556))) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206)))))) (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 11677319203) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12885426211))) (.fork (leaf 12886237248) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 16912449571)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246)))) (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 131953475846196))) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 105565330604086)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 131953610063926) (leaf 136351656640566))) (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 13087801408))))) (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576)))) (.fork (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 113263388508236) (leaf 116561923440716))))) (.fork (.fork (.fork (leaf 117661435084876) (leaf 131955086458956)) (.fork (leaf 136353133035596) (.fork (leaf 138552156323916) (leaf 116562057658446)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 136353267253326))) (.fork (leaf 138552290541646) (.fork (leaf 131955623329876) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236427))) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2302091))))) (.fork (.fork (.fork (leaf 2482187) (leaf 2695179)) (.fork (leaf 2695307) (.fork (leaf 3022859) (leaf 3022987)))) (.fork (.fork (leaf 3088395) (.fork (leaf 3285003) (leaf 3285131))) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3514507)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3940363)))) (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 4169739))))) (.fork (.fork (.fork (leaf 4169867) (leaf 18858770448)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 28522446864)))) (.fork (.fork (leaf 29327753232) (.fork (leaf 30133059600) (leaf 30938365968))) (.fork (leaf 33354285072) (.fork (leaf 33891155984) (leaf 34159591440)))))) (.fork (.fork (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2482323) (.fork (leaf 2531475) (leaf 2695315)))) (.fork (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299))) (.fork (leaf 3137683) (.fork (leaf 3285139) (leaf 3481747))))) (.fork (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579)))) (.fork (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4137107))) (.fork (leaf 4169875) (.fork (leaf 2236451) (leaf 2236579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2301987) (leaf 2302115)) (.fork (leaf 2482211) (.fork (leaf 2695203) (leaf 2695331)))) (.fork (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3285027))) (.fork (leaf 3285155) (.fork (leaf 3481635) (leaf 3481763))))) (.fork (.fork (.fork (leaf 3514531) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 3940387) (.fork (leaf 3940515) (leaf 4071459))) (.fork (leaf 4071587) (.fork (leaf 4169763) (leaf 4169891)))))) (.fork (.fork (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 22080241710) (.fork (leaf 24764596270) (leaf 25301467182)))) (.fork (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 30938611758))) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 34159837230))))) (.fork (.fork (.fork (leaf 18322194484) (leaf 22080290868)) (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 25704169524)))) (.fork (.fork (leaf 26912129076) (.fork (leaf 28522741812) (leaf 30133354548))) (.fork (leaf 30938660916) (.fork (leaf 32280838196) (leaf 33354580020))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34159886388) (leaf 18322210870)) (.fork (leaf 18859081782) (.fork (leaf 20738129974) (leaf 22080307254)))) (.fork (.fork (leaf 22885613622) (leaf 24764661814)) (.fork (leaf 25301532726) (.fork (leaf 26912145462) (leaf 28522758198))))) (.fork (.fork (.fork (leaf 29328064566) (leaf 30133370934)) (.fork (leaf 30938677302) (.fork (leaf 31072895030) (leaf 32280854582)))) (.fork (.fork (leaf 33354596406) (.fork (leaf 34159902774) (leaf 18322292800))) (.fork (leaf 18859163712) (.fork (leaf 20335558720) (leaf 20738211904)))))) (.fork (.fork (.fork (.fork (leaf 22080389184) (leaf 22483042368)) (.fork (leaf 22885695552) (.fork (leaf 23019913280) (leaf 24764743744)))) (.fork (.fork (leaf 25301614656) (.fork (leaf 26912227392) (leaf 28791275584))) (.fork (leaf 29328146496) (.fork (leaf 30133452864) (leaf 30938759232))))) (.fork (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 33891549248) (.fork (leaf 34159984704) (leaf 2236483)))) (.fork (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2302147))) (.fork (leaf 2482243) (.fork (leaf 2695235) (leaf 2695363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2744387) (leaf 2793539)) (.fork (leaf 2809923) (.fork (leaf 3022915) (leaf 3023043)))) (.fork (.fork (leaf 3088451) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3481667) (leaf 3481795))))) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3940419)))) (.fork (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619))) (.fork (leaf 4137155) (.fork (leaf 4169795) (leaf 4169923)))))) (.fork (.fork (.fork (.fork (leaf 18322391116) (leaf 18859262028)) (.fork (leaf 20335657036) (.fork (leaf 20738310220) (leaf 24764842060)))) (.fork (.fork (leaf 25301712972) (.fork (leaf 28522938444) (leaf 29328244812))) (.fork (leaf 30133551180) (.fork (leaf 32281034828) (leaf 33354776652))))) (.fork (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18322407502) (.fork (leaf 18859278414) (leaf 22080503886)))) (.fork (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 25704382542))) (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 29328261198)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 32281051214) (.fork (leaf 33354793038) (leaf 34160099406)))) (.fork (.fork (leaf 18322456660) (leaf 22080553044)) (.fork (leaf 22483206228) (.fork (leaf 24764907604) (leaf 25301778516))))) (.fork (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 32281100372)))) (.fork (.fork (leaf 33354842196) (.fork (leaf 34160148564) (leaf 18322473046))) (.fork (leaf 18859343958) (.fork (leaf 22080569430) (leaf 24764923990)))))) (.fork (.fork (.fork (.fork (leaf 25301794902) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 30133633110) (leaf 30938939478)))) (.fork (.fork (leaf 33354858582) (.fork (leaf 34160164950) (leaf 18322686064))) (.fork (leaf 18859556976) (.fork (leaf 20335951984) (leaf 20738605168))))) (.fork (.fork (.fork (leaf 22080782448) (leaf 23020306544)) (.fork (leaf 25302007920) (.fork (leaf 25570443376) (leaf 25704661104)))) (.fork (.fork (leaf 26912620656) (.fork (leaf 28523233392) (leaf 28791668848))) (.fork (leaf 29328539760) (.fork (leaf 30133846128) (leaf 30939152496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32281329776) (leaf 33891942512)) (.fork (leaf 34160377968) (.fork (leaf 18322751608) (leaf 18859622520)))) (.fork (.fork (leaf 20336017528) (.fork (leaf 20738670712) (leaf 20872888440))) (.fork (leaf 22080847992) (.fork (leaf 23020372088) (leaf 24765202552))))) (.fork (.fork (.fork (leaf 25570508920) (leaf 26912686200)) (.fork (leaf 28523298936) (.fork (leaf 28791734392) (leaf 29328605304)))) (.fork (.fork (leaf 30133911672) (.fork (leaf 30939218040) (leaf 32281395320))) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 17651695740)))))) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 20336050300) (.fork (leaf 20738703484) (leaf 20872921212)))) (.fork (.fork (leaf 22080880764) (.fork (leaf 22886187132) (leaf 23020404860))) (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 25704759420))))) (.fork (.fork (.fork (leaf 26912718972) (leaf 28523331708)) (.fork (leaf 28791767164) (.fork (leaf 29328638076) (leaf 30133944444)))) (.fork (.fork (leaf 30939250812) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159094112616011870430550123876353,43893531317140859200334999466348547,513829190448619188720340998,304684727966685084236812296,29856974738307892275596510602104842,244597423605448176702958263867608043538,186104251986542214742887145169368649748,51427902872695093974272746976230407924914214226010819558379555,244597423605448176703030374238472605764,29858083935002714665165517558812743,297767599082865471574570125482344321127,249914984625695158228834904699001540713,337644682622688423273183280481670402211,3141204064020290270078965462633371511367058969918123690190293781221578,337644439144631823594504201035474407628,20771693305280312827445610525757657,200727545010089187232405967261389066470,200727545178449032575217684647669960935,1911588589766211018007340781806,2535586541190792238241093783791,3644649027684030516660369002736,128285268900949185862378243774988718322,51427902872695093974272746977366401126084364864511451104284930,186104251986542214890497141950568993036,186104251986539797038821883895200616723,43974660955555465882030788471492891,204715715923834479875035254791665914182,124841914813891371323721809505326466166183887325500471756721061753618309923129402622841164,22717804197570936019325552790081982,315253780724702997814906916639724085168667928853562151469649374292951928295621690858837756506795790833927392736678355,11927314745159501445871332329165271,2795589178279578608743152335584827031729545696354209436123,1867659476975681664818350899781851847920916941986552039268664640646847274743501305,139584736488607552560061862366709514723177783038463]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2222013381796196305753482652832100616959880150365813051026412714424410621454017463613196045851660994291021916278313823423040813154494776088680292751277209301528038156731635948074516412737097909281013899661398873329390255635747423215472376641153628754689376334053310542043227690118768455256616812986476051150086374510211805263521323149900959195993918406825074128445246512010980116668793069632767775327211174199706480054640876395741503925212021451719239399776224158062258209493313391535977163283442692976846165809188324392994785376454997785876457853383075946070306731237162876551019564751966694999841504817674924360986036655518870863712205753333118047959144093849385480374687069536138703024912791313712814718485052570803724881572031085010077277687622330755397025397393338138360566976007889645004850254969458367664385468224151262276653676674319083245665849031312823439759306325153999507332891281293881787016447997882363676667951806798977791117991747568489195885099037259918926530505235709991053326519061081951617175652406425814836953184733635460724736440161832196860893740526427663699266886836308814431279324077452043712284517784862683034453863935312316356596046283260193353627981519856645240944661523101718914967774398807123832566889709074379844592371611054495487878630306991573229149644984372959571478161948576798877418925167510326072403054274256839222245830816612250979227711603537599386209770060688449026709554967059998920417129535904991350947679928120681379071851653176791223212384035531528701624639677604887702114059312990829061149043582686713167102006051752865771680361176007705958167422745450322319684170641458994719013889350453952350426113699133925695148954303482426440450244671877560535702799936134879304589737139276048932139391552763628680355821835568002178685329741545677892421215860517114610401996237840162246269654333551178015516236719339658949223062353990067505987769719289683321711652411057032998231184862144748054321791451113584001765498683460553632457929827975661552393666240198574779664937947061983650896990699126950875855389992231118503243896311724369405048621086471418175138898363795047125944688904143560152570256022196847920391464784024419301813383567757597362766169578573470753409316102434909252018138194781421494699478253039165764059226412847009694631955703961201896044548802239502456213715722666039520256761216942615548062770665088257103151551727622354024378244138211637468812580464510147669645311385280618853097653912232123047770451590037303656698749911464537987382744578690352914263927350534186984429973111415419676429915423238063707603404483534298842104534755946218044381067215416049296315515327292210687997587211074660548884156588081440326458871387849045653833980828680768868596101931744659533509659472396929045706260394085443213542517954046990721441747884215098445230734116735525552833100713698995930574361981106022226925497554389877851359947140987696237446433434)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43567507215594198805125342282715676,38944762041267400733681391961641515,252573765135816230549585931142220649046,227315350190570389196951895310477333079,42512821916204311943080085215842904,694494260031045305145744858446818013425355408697496174,93546453467526608187569197634639948362940459422326,180786690887057399296261342489443832440,24502874215652749248897149037777538,2341300876828104719811335405163223560131203,180786690887057399296261375476134843013,4536095224758256227553485591174,32886730854116157514563312765433374896712696566410,297767599241321796603098800669432222348,249914984625687904231195323970551976589,25151990491887668129870123727786639,329669314529127012267222960764056244880,334986226631124635566015799560618381969,4660951431707867745108960403071523458006082614821713953097784756995080793989245825267819395218854795041411764,2177945403340812686520137377560824216294207,19148823191266106692505162491794257,69453588510943373620175882857872405211056676319624461802224155695815055176129759163677321424028144552,9220235562615784261730175937934019115115461842405218358230,36754123136655471211105567013671912,33207904665252160476138,312791155337428345872343505420351892179608420893871363281350562557543329885640804366259677783927828702716585025049599]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6566675220632859310014764952458897805235980871292145292341876498673274669698639188003087956656539214145415391949833129079174292120881097556982726065809682345343740735961683864770289081322421497710124175249881792092618982345760685303349041606407504686496505067400230428663540622109183951274602269022557395630983483741469881830660149355275261228175792424273645378456480953546377404983978270274501557810839179461329631500694745893378692136567842656175437177555500147528208113467585235870361458373158964838166036878954126717733226658079564504097011467618565934195087634677905730493841935836829465065668842116853927661749219495840409680886309919867077672155991337973112485936166803065276991701696664965504970022277304690035704753095328070136329310527255771259395030613668403685027135494086428989272922687250964016069852071146772557047134242101342067010272847197131290508739692548465982522717294494088339231065793428782671296985831892776394866044814700496443856825879143215163273934533155779543944866816726769471397432191833468194235187168776787012024945078582286590588200057549392173070692409220053346968114703432161659612797381282321147175852400880864725057622842082960582154847385371630123116055101476337720145762029032727589646886731146186676904789270520599411534723725433135308425411396808113238567286796642162178292394252830436234203593343301927728907413005761604030259600719760362857702666481847823517540550695437924870120911265134935367652369738107669553203669985567766190038681824176780144684948248684443180627821022680445295846381008494836011994597820259923851694945758299162445741252390497676956731763155551260324896912519529624703124865526745587912260324944320445842842565585921743544997965816236019341904165718969573556944479236376337834707431854892981235758188066436547037335466570980965410310965959623895887071074147204514263874767857864951566597664519822270906529058021441760804659433885903796313521228939989483120419183322498637864161222441937050548999147962294960074718258861164799908939684517598415497619334533800698274908114939106886743613013555466792367961545377095111867295850793391822128768032951789070371420114384404746890676838211916113115450219690783212489920377036849106239327480724585782263519999571627462545666929453454064415444471799503650344152741083749837179313820684683257338749681444938380178602528985354570713359156553346553670288608326985727975049240856914064607035919088199161984900496977826109690130951021552326775127635607508763179753821862174792549693907711400939784916753250816946339176273467986724681526931591177886774354174909437287657808246921719840304800092759070099055613627632818204486328902854842954317423963122675069084548792868072250703285274790616550804923201440402940160099313814697351823835169831856611358024112565636614170924169399569765781237655667236671039779410024233711310525472927864938669854973121101319047604511891261565307845)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [38944762046103104174287087970194435,22717804196366732980586534314742841,2308629783299049774904388932634775343338675,40891873363221060489675871935042741,204715715923834479727461302201989502134,204715716399240931661029344854877541560,43567269502090665129625028923593914,252573765581478272060221599536183153852,4753999269073820604872522732733,22717804196366732980586532435137727,281811994949073091083036218040371123392,34400878286054996355003299541554371,140940973253,145237710022,3644650234838908657026756777161,19982861662626053416401790695795479808386798795,281815159004971260743622292214492959950,337644439194149424428049649083057312977,3644650234838908665822849799378,41216362200273177183272971102196949,337644682622678749505226878858565653719,24989711405599679413259709092336857,147387618522,42269670743487100654289191162680541,29856974738307892383682901658997982,146314007776,139865003233,136650200291,310727143239329597863498981,3347527697054309484932488565990,146311648489,146312697066,334985983202574757716887362800646362347,3644632100508856551023087981804,3723878398533872701730916635888,30506011848043778176203174583112946,2991094064391856910206391096564,2206991148294064896001969964121238533673771585601999574264,265862232723678548598829126245079848187,265862476172014914599720371987679810814,2341300876828104719811334990829858818790655,43162096766047774152942870219265280,186104251986539797038821883895201076483,751328401830199965595201289394025873053751355124290820,43242750948432238402841872903017734,61873980822817709363727590869100337615408095113630253840602376,29856964834787577992554311409112331,40242836255903469238386607995000078,29858083935000943687662457752917264,289791500574969112473387018223030506769,41216362200273177273388948142855446,281816538773338266188432059822844941591,65237779730555785761219125939610855177306381385514835686344072308211167673927351936038047393384299215013906847000,265862476172014914599720371986606069020,1644360053834124907879560590187592115754277,265862395022569459364472591800288679206,32454242362093741088905258800256297,4575694797429831507103958144300,2003742094175831478059071972453712238384433,4912455596463784758257670165812,2911758289621937579575088452917,148459853110,37321971159045143031472553543996728,36348583891762914624395108503524665,297766625527204496884829701561064101178,20991059103942353009541002968948684076640424305316057674147375353168287920406441146319645979924583603406960180324866640155964,2504627776457083889428273678758212391048512,38944762046103104066176506045404482,149533594947,337644439194159096572332202881644893508,244597424051106590845695162835050861894,244597423595537402833829644264231376199,244597423605431251003163465779297949001,7405832655303098032860190200639126858159774909499028280651,4952060006904763897976056321356,40242806545342526425218438690805069,41657524977320113908159717963498964063937754142033,3961659608259324773984574608724,42594189297145527381072347183256918,35374632025900666463176820036080984,7413156490676992773652318755940502629709407673698872793328829348663122741239224602469592165143779235290256729,4575714140242945341170752361818,4912455596463820795857493038427,329669314529129430118844100839923422557,83725506942147299769180255957277744220964241320049792995226109978623667905052272990977407555860454630471405507934,44542568424457712653901311507502432,200727545010123037155373195676716569953,206045106198739534249954757431967028579,38944613459447729001544549563110758,41945152189828673927506035142104426,27099339509208760423651869536490860,17841908446492996245775707139115049466559206767,1408687486448392713068984534490515014759569891421060681697388272601024470626738814963516555117321175950992699249348029678889457522032,30830976061325863755319075577107827,3268289863133308068728265839988,30506011848044368562085525836174709,200727545010068633427437175704557557112,82523053139767097156500841891721603662947891855008733221423977001199176884193593467923993668687453054519054800250,305741993383089884747231710163694392700,11280364530980378038400388012060403033425221266563219854719,30830530399284353119650679734310273,305741587804222453912633502745214981507,2562385144524212973544580221246659489316452256002836186443013230036712287992417366779618911865863832106253088055577646470,38944613459448024221507322953864586,2911758290802529200292499756427,30506011848043777671793419247850892,2373977959347879584934389398718513078211983,3941850149484205748954369037712,4476666848432088471460024292753,30506011848044368562144912618558868,253903155380969617994779963607809234328,24502874109260193320881697697502618,24502874146735860711267074377717147,5556157812406466560071081203101,204715715824799277322554708348766393758,24503042575498092871262468245460383,20991059107636591832339501847304657818755474896704444888396093752288842463213291270813939436754896037261355837937224228378019,5031294213457524220588436395428,3723869935167475475813290907048,29856945022911245589494672979957161,244597423595537402833757533893366814122,1481023850745307100354381416260042962179499,2562385144524212973544580221246659489620046147983845267343202543794914806394059558380808925935929676592914047708573046189,20991059105173966445105167223978254953074012317969245757910999743441961182656946753395739343027010152778505069073527826650545,2351395859370680933709958417440638025932855043324723299176850608440637018291667941180607981434276128611978892766258384095559075075508,265862475865002157194043504385235359160,38944454997077333451023074685097401,380176407275923842260080016913644009504578146004178362,180786690877146625427060612515202602427,171958756179495754050479183790157481500717403420789269532614236269586515602902625686138492862758640290104048966878422213100410303,81921826238576995850258914575646939630273213409141219080824812671451006071692412181872834177351688548041481098689,134470283181828374355261384539073572209962262992322,32453915510862602248077773164025284,34401264537855543892709526683784647,42350324925871564904188193846433224,42674843479529991630971349867009481,42837340469862738669863241236420045,42999599746691952033254819246708174,42675318935560134062768136188401103,43486615319706200879726026239841744,81470906062684419870406354584359980674683586073097805919347110645952747240942248885252256517411076675560747931089,83875813667444825095765182715472261790716285003179925466951376600801729282659607931359084291757079827465449346515,82673359865064622483085768649916121232699935538138865693149243623377238261800928408305670404584078251513098638804,82372746414469571830013694850230492339529344458531616496000612537985190204514417003017864385041564139023612614101,82973973315659673136353401883008562618537519191052146382901679026697435714943756764544571328628064926999787967958,83875813667444825095862962432175668037049781289832941213253278759765803980587766406834631744007816108964050998743,83274586766254723789523255399397597758041606557312411326352212271053558470158426645307924800421315320987875644888,44623698062872319335597100512646618,45110475893359959425771834543511003,45434994447018386152554990564087260,138791065053,138791327198,138792375775,138789754336,138790802913,138791851490,138791982563,138792113636,138792244709,138792637926,138793686503,41944676733798531495709248820712936,41944914447302065171209562179835369,139867362794,139863430635,139865527788,139865986541,42269195287456958222492404841289198,145237448175,145236661744,145237841393,145238234610,145238627827,145238758900,145239283189,145239807478,145240069623,81320599337386894543821427826165463104931542389967673447621844023774685863334913944870579781514451478566704092664,81320599337386894543919207542868869351265038676620689193923746182738760561263072420346127233765187760065305744889,43893452030941640426186517068977658,146310862331,146311386620,146312173053,146312369662,146312435199]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 15561263149633106087145429669528417231463717007954877199660092755109420316398570819212789875603810864713305135131961778537760336063027671070211898731828686666279091807796148945732543715490748917029514494304036435141406124749580892388500499304393739112410505175280055066849465627176853615548471996108981562972274060023313593835001261264184482174736305121524030702451913773436266412809179589618879190202288231263148566852746870282359476028417909898760305982915433228608682415574282309047412576995915982191034977809088125768722243056810067017209177618438248480861626996029033106030664032744083082700756032543725547281895403919831811809183511251387979114986576966345805057806757687296389081727140041692682327729400326040395240006272629200512361559687406589291125837983963115401453709854283261699895712304784157929061742664430191661327476428999170583924494860901376754407337093951708102186955295584038501736503819074902839812850257444837457413356394165116858108613871205718821573596713769391061108151161199874333458507832162602124022486225783881351139243462011777457594500673444098158679874297049014954561142075103793497236961201151522118500137173055793960310914442737553634137153378183166321127905455830176795284388818571817588559818077448443410463131843174755272599981002652569751865286472003495770756680752307564916149320808593037690162945545778506454362103616581111924764336888945800856223459651564776932557777752037820439740823593560894774698321419549693828430659657751770976677035075197478492552569226336079976179338210706243754065787182155651417680086284682801060977999756304683342724313235693581111926685657275959255188073368308044208139762798169667626285735755525638759324752461015537279405510624729540875660418622690025410876029015879596495347765712314801499872167119092296457327608727160321401080389265691539824728103322026496109237539049472778242890902460753382029505754095917724908563532764862620841683336301776553656118231239187183610514878069416457031693137689073262894099602589070788654366630732682415857473286246126890370833204106713472570795877972771971401956848918649399954839313873045132442518016064724622635311041637654209093527241442872904223277066023893625051037810733507391897272105687056071592235575593592537687810712990338226951916368743605978409182327310368357349670277980580137155525995244234669785467637098623348794236883858225533241082262522650951061840608373811588975472406583647052588699055105458498587553588351808329660004995290577194512694019671186669096836354811780623043692390418881383339616127766120246146302133371760815254469476624409322843563327558665350662691932076060707823459898365699839580945679195241775953363156257255982693557671253810039406428442123103634307820751225515768198278292927565592936004276930853255981332108813375824577505965771412763445553635458256515585798160282500850572288242752856975758863410567927719140291004629987879658290267065318291547309198826074489694263232441748261644352077128810782670751159496022115270669833190439287767707114712404008485711576418797453637891163982831840562581043842592844320475796834408546960199455055533866729769514748139664113154233136189059511701764129936282192572698621442981791637133207777654174795601861276896617874213666124759966320792151539675752541282813051665624159315960748611374489982104259728530255470813375861038771778915458770697205693757977475691701926455121678497957455574984428986365701723412958248694794125302183629153703436842277663019926616062725036581525249558357157055055231173302145930718568252234532096263693616210620917520974826632829315752319095568655916588525964252135528430459622570088921349598163147039811446742578633232080306748229245905673414466991836833)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [81921826238576995850161134858943533383939717122488203334522910512486931373764253706397286725100952266542879446529,44218049870799285927118155486926338,140937827844,140939400709,42593713841115384949275560861865478,142011307528,142013142537,142014453258,42918232394773811676058716882441739,42918707850803954107855503203833356,143085311501,143086884366,143085049359,143084983825,143086753298,143087277587,143087539732,43242988661935772078342186262140437,144159774230,144159053335,144159970840,144158791193,144159315483,147384931868,147385390621,147386439198,147384997407,147386570272,147385914913,147387487778,147384342051,147387094564,147387553317,148459722278,148458673703,148457952808,148461098537,148458739242,148459984428,148459918893,148457887278,83124280040957198462840548924499673941956066587529263108325043489911422394622933229450700612273953842495230154287,44867086978116139380684467528078896,149531694641,149534316082,149534053939,149533398580,83725506942147299769278035673981150467297737606702808741528012137587742602980431466452955008111190911970007160373,150607009334,150605436471,150606222904,150606550586,150606943803,84326733843337401075519962990055814499972416052570322882127176467335913415481612752504114499446955418447580862012,84326733843337401075617742706759220746305912339223338628429078626299988113409771227979661951697691699946182514237,42269848960903835281478738002482750,42594367514562262008261894023059007,42918886068220688735045050043635264,43243404621879115461828206064211521,41945350216704183943947613135672898,167493600068568106667903728027558975044,44217831937731452542039522345358917,44217990394058842542234905365321288,44867027501375695995801217406473801,45516064608692549449367529447626314,164843419934070030979772996301038032459,159526507950930367488157768059916392012,156864482255270293048355539223127791181,167501875925639862725580610421598852686,44218069680258061298283212308616783,40242836246231619887554211526121040,7963596158515110566555069084425153219886032872454843947672657657823951548811615454709513333367870740039308881,37159692081219635016118158491752018,5031294213900534324130001360467,30830976061325863755319075576125012,4912451970867007620265117259349,29857420399139886651724736125900374,3644646609242095408873055229527,37322020676646271670718814619047512,32291636424574613711617968346076761,3723878398533908730527935632986,3723878398533872701730916669019,3723878398533908756916214699612,3723869935610413541557664487006,3763492480381300689683561191007,3723878398533908756920510715488,3466348180898894755140371158625,3644650234838872628229737813602,4417277155518394959670354581091,2674044787859293618926168249956,4753961791930654664802058638950,4753999269073784576075503769191,4912455596463784758257938601576,29856974740725743914825768683083369,3307908780684068547398021355114,3307889435804919377075756275307,3307908778618033211142551574124,3307908780684086572792720856685,4674761433972263605541853206126,2753282622960706511864854681199,2852329916837526664636671727216,4991683760158784831759117457009,4991683760158820860556136420978,4952064842608042356492755146355,3723878398533908756920509666932,3248480404358026903089242707573,3248480404358026903088705836662,3347527697054273456135469602424,41216362200272439403626001102968441,5031297842006212819711761979002,3446541139975180761164048897659,4991683760158820886948710454909,4991683760158820886944415487614,4991683760158820886948711503487,215350837716757361802056450171237144192,3684259481425906158219733636737,4753999269073820613670764811906,4753999269073820613670763239043,4575714142308998702820921644676,4575714142308998702819847902853,4753999269073820613668615755399,4912455596463820795851050587784,4892646137688395506226247964297,4833217762395335503453115127434,4971874301383395579727426819724,4734189810298395324043813131917,3644650234838908665829293299342,3307908780684086572791647114896,3248480404358026903089244673681,3248461060364195340917863093906,3248480403177309174984658392723,3248480404357900795702069696148,4496476307207441694694159095445,41216362206317068411627154429089430,3644649025913053013600563107479,281816538773338265745710202053815703192,305740695368295163999969028906449016473,29856964829951874714095794441852570,3307929330356966659838521579163,41216391921713714539212265485670044,4753981135186490356633856153245,4753981135186526394226968139422,3723877190198438993646546851487,30506011848043778176238358955202208,40891843652658051479112226904381089,2562385144674556450818501858395777106901175326797165360108862380135769411778639312935258496879654325025167042961528166054,20991059103942352789365134740009458191005542409764315128492942180957271877640795396380415212084267267015846545338267238241959,16414829489969283978913743081716961672618579624,30506011848043777960030392737830569,26611551472501989533895802172479146,26611551472501989515868194491078315,30506011848043778176203183173146285,35374384433056663332731560012682927,1481023850745019859579198114395175669470896,30506011848044368562120710208263857,29856974740727514964384231824332468,252563705030931376126233574522846287542,81320599337386894543849952298259388102625490464554037447683731988031701965927257501951632539928414887888147289785,16513752838714376899926857616349705705865560232220982001685544068067557850931309680320,183031464751641103536660631728175420662917198118227765445862597987239765235174267989104324,366249468343028108293305653520233685140259164849361764491907299909017372558724669695804544853212822123973112746130517218732119753,674797538627334732431472216736068317476021348916393918477913240574343223515482459491422174912280436233862437251684043,265862395022569459069324686621476656845,265862395022569459364706811967606888142,1481023850745307100354381416260042961983183,1101580559825538052023627637069929890192535368644171472,305740289611161948329642283204863235794,29856974740725743986936147869996756,30830530399283615249872336041449174,265863855375867962913309200399693518551,305740289611161949215212099532488087257,372203474579307724337596985681841821403,244591987919657472651178308204752180956,38944762012251852933385782236813023,253903155390880393487528392234463106785,18912333322331181515754800965945748105815398115,41216362199064251453774318968149733,353584951541336113086410922290035365607,38944762012252443301271329315493608,1341088528850492736476855757527948571952097170453436140,26611719851690145441419647567271661,10986125392613375762481839445478491177377764888587490825966,297767842154864438117377160821046515440,343625801707538601640221767035777259250,40242836246231324721562065900443381,3961659608259324773984574412534,10986125390056506204159271931894597133396866912175551682299,2562385144975169901408630596594806862641049181726616807665538788121196589747716219581779716400744145173307188527165970172,38944762046106646003185838929745661,10544838505996790878585371873455051089480949450164382471934,84326733843337401075519962990055814499972416052581842217620046682395407079409228138792319646297386498662126950144,32453885830526723783090145503745794,41216391921715633288841700593538820,305742967057593103798700479629672978183,34238985495089327422093531833014024,37159860451945310204367207345002250,11280538137644487117459915507465246349910508161107757504267,2562385144674556450818501858395777106901175326797165360120381715628639626838132976862873883167859471875598123176074254093,83124280040957198462840548924499673941956066587540782443817913704970916058550548615738905759124384922709776242447,82973973315659673136365633548250961632392665168421927070068076206511793784360838914795135902050170364598631372561,38944732330706457938591391767598867,32453905642403350847595833979311892,372203474559489802933572223882201470742,4991680133381362016668612302616,27748455804794756830026510030837530,35038528731028451527803516647825211672974270867096593021205683231913768379991958609622146022464954949225080991563250143434526,281815159173344405303593612030386640671,29856974740725743986881163159967522,5031294214637899650934769096484,1644359384108484352579628945579573525255973,196210475538831934647383962920441103879534943508267,1644360053834124851057981014944960557258540,40891873368057206490011954241607471,269408099156990343750078204944663368059641247310124848,200728924837970407901520284693912000305,4575714142308980684023291909939,353595011675925481313622101479824365364,7413156490676992773652318755940502630261547381442117896323609817645284777435313320243223089556781173194200885,16414992826172372786782687032019830715854657341,3248592836820578435619356940094,297767842749079284194486322639906281280,297767842749079285079930038177964758850,41216391921714895419063365491627843,5467043063247482092334091999044,41216391921713714629284258033080133,41216391921714895220887385137387335,134470283546630348015702813886870229444198434117451,40242836246231619437187652528805709,337644682622688423272516633379289798479,180786690877146625427060645501893613392,4912455596463820727671933409107,297767842709465202494686367860962367317,3248480403915305045320213469015,40242836246230734317731287641003865,38944762012251852897356984680978266,94116324135351498117901902461906516529653906346103291391351694082085725637812328028739741106058915789929642928852305689744782440681397179876580066957153,341258444614200919313745958197302217302307576102360931,2814900155290158374912647394560452309620581,7405832655303098032860191580090586048660726147649689098086,40242836246231324307301269463537511,253903155380974455616898176337311635304,30830520495764334128664042811561833,40242806545342526317200218160273259,40242836260739172444787531461334892,40242806545342526317239799772649327,27098557110553226165562958680627056,3724019842854803642141376255857,38944762012252443247225932884711282,3248480404358008888690196354932,88431287059663199562113333663126607758584455468917,171958756179495755854398438096742450567347767398129762694357488823703667137232163299545791483620316774620833936940665824333633399,156864157617870762744337563727712851832,5358087406120805716087221327738,19148842992262549350840910433326971,446096283949101959950210942,4446986516095056019600655914881,311059148814575586827084950650304993155,26611551472501694385977413647636357,11683460271360928952060639893886856,81323296498485094913502734922044960919753676799335816373539695034311736607732290427847289158475556069720918693770,138253991962742876746046859520825104268,19148843016445345784024781799430031,2418061778113835569550953163873264647633763368016580408897645404651488853318881725657969615540234433252550568167396299666178873333648,26449272401930184010181749831210897,2505891692298831159309896882067,446104400660633770826766230,29856974740725743914823576639248280,180791640716103037802978328794078910362,615378959296248039395661725,249905249059174629048298761330619094944,269408099157023010857464874322448136472502234062624674,337644682622696886934710375181049501603,3836087548218650282393803440915119821295818661,28867913632688955832885666729829324611443595777959,297762730957922875883280852911151650729,30505982130228099601562316544186285,29856826164950110480566163481204655,40891873363220765341772897511544752,371664838839357824815993140167315242457173085150348010458484309459470700640565463445931986459071898325752468198447254721584535476,289786957275600186021736869247859726262,297767599320549959117363138262976174008,30506001942105612253966901412796345,371664838839357824815919743725552323638844081993696275858358349288316771813645275683117310012210012089401655663030600650511718331,200727545634048443732645679314963470269,200727463880430218673145489740817438655,29856964834787577434037588602558400,3644650234838908665820970751938,7552976174661301892335813327641244744110839241662768879559,22124680549787531966599505094049096421189523402,40891873363221060201438898713958347,99641144941283182781436525159094406675743982291002677165037523,30506011845625926572996116450416597,5877887139399834095167569058277640282284994991622369881217373697218521,30506011845625926320801133582129115,22068687852419423748623281525495773,281816538773349146078086733716388059102,329668746621658110463587248389175547873,22717804237470210811408947867817954,107069113233770075964654000251119853755270839671903934306424806,107069113233770075964654000251119853755270839671919328006084585,297767842154853557047076814216054708203,2308629782974481707271758689410057663420396,1041742300027648121659454734575142978405582151581571055,3723877189608053087101741963249,372203474579310141894088338353777874931,3723869935610413561348873787383,29856964829951874786206165037914104,186104252313358385261837534523937789945,171958921685594813607053776182924196137640819172009032303541922305605754237954140004844463126393126098076298906386074796898228218,11240925983341441521007394059237973753093756924,353584464743682867896637870471059150845,1377018814961397298710094143134070100016189727008233470,30506011840789780554707222245578751]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1171890523650260206089980440798495024961442438801478366325461515662195183052013095428488744926748892119045229074210823245084140315946825210598299088401706125411365004464903666794818345568762811751762585759102927482047380378404921035903001316396235995325666400790421343506006607259529056252786718863691843016224475331299859233314733055364938879679131245165071291836403391894776232781361206135371122218637696798282858541319485537252326265804597770584320672829274963301316311015317417078799747098807015990919328103184106450933415112716788333015753675851612425645851465842705397065158454722034189885981659447889557373140150749914991159976264022730132101684706976648494464288135173897364560903133890811994155064857260449128331752809375217370420783440008162547036365379169879134784671256442578816231128029759027519645628701840064553975698598633506559691113739367655803523484102067216231886096874891734310344218829693789551257881381864348916371727569284609930806737441044441778337531421064006275594689715834145475319692774153311891230573399385472298846675008410238590666400703534962032103917632344351140025275428043094817918705745469103698061960322528755468056717940298612779672792557237768432504946880043156561463766894001574138988833453075505851684749851145507453681574797365127074066179429812812696597480867445648461732032922643490005543884685292216329076374290255824495244920757319749997227041580928812118666484150948173231558786087647658303602803707088204512861164469177048984336268112983981757771295921625691405088774769301842352530574384184812016870424212318537968830957646645076040102204659997624656839673625924267622703752711862516274484507137438120231560725404370905419740684683483925558641848930359281702499326467939332019827902334652972563671997461889468787585461639156412166113510243722722070624198294583021997883128346280713519324079372011491966176734973050729433778804642730682836962970822653613961502923738147130102780267062529528058708945126898520264489398701168456862947930735399852871895979701581639737035149554255745226028416251265560985249310551411295766276576943793471233272594323096348839998499953394519638603964879899668568452655475572771369548402937363890434862928907413972143609470356551721596640336693682612390874702399235212435306128617292331161085351832733829643056106620393261905055362586993000023655371564823077372266742757974381886770617169949771198186365773469433388357047676112725077684064588335880255680240979700903741796957667215355504620249259631429535188012645846947311502907722563984965174396942905710943459298632087076362028743759560197649146248855283682078922697510989217748927249615849475207721587447864662040969748841620269738313993254517921665759203099329797760463126761671247362550283060707469209914732239429235339807149005270376103368888309111546222402761647007112817332172482316390947036657163117066390902995085074094774996284529232233561860004543502475480329840038724759277509792003397238671589688578663068553561616509228184836967880757606652835419578443211854618687798734370286593625083990427298209931635656768179466635717544600139920272425505885702572241893924401320010993182435754219368428443021160069427423781495025613055396624185764096968821697958996267328089444735415988240020912686684205293303824756168438599662224477851343104589934711172363979832234933880789282949955987111449396600009835154773189077121589677618472270507537318235463125213295551583370857489704954402400335018536634638167658723678557738424684309402094203820861693462448675738551549716172801162256314555468447284069032082662210264137979714319482034811820292310749764333621128049075562678261721723693846124710431793677731221043700220760625776039874918357859698376110867164823061528279138002232683699474179330214220766144692666058696948558824320984944204158308272833617436590859136761156000988822807865586150236358534295490876994596934921764744364453430152350394992944910252238680152105899729596726173020834078217603878692620556751389855923857678124280426382427535301745822951875712657027342701529118552773402171651155757408616594857789385297010004328785786302306788286552263764876040305286382258307808296787923884535715348466563252797390214984307231438973996502182)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3723878398533908730527935535104,27098388727737259745465289083918338,30506011848043778176200975827376131,353584951580955029456525739244800514053,206045106139284562441307294615890335752,252563705030939839788697532302248220681,353584951561122601090581810463697344523,22124778546456907211651537655579851570307045393,186104251956814728986137381747525163028,12163153803728328577565910284213938512085850501961129138199,30505942512518736502702754286442521,40242836246231619959664587495086106,269408099157033899893044085076450046244453651451058204,22717804197571231167230731606038558,287035627364585074915766435255921340531836658839319764661681299104794053693399874708084231624659190693920667402468351705731930152,24503042582760059558288850816505897,30506011848044368562078928765491243,2079974648880942740413629302058325539002413,289786957275600183955413381805773592623,350936555684355638941192705867319154737,40242836260739172552926703639762994,27098557110553226165562959485933619,29856974740725743986942745207380020,41216391921714895004714603023603765,1524566032273753859441949344028639831300153,22717804197571378615075934646605883,36348613544294975356118543554844732,354245183993957794326849152608494524478,180789044280397931634582743388680099904,186104251976621769467129513556234737730,40242836246230733993472114470328387,180786690887050145888953636101090940997,37321971167507476194809173950994503,2504641069548526305335372002714241869420617,289786957275600183955413245449687636043,11280538133259982205459231384879482356524236259778277808204,3307908780684068547398826661966,40891873368057206742191543141800016,30506011840789780536692823468316754,244588337076025294150126596262206150739,30505942510100884899502292956059733,353583896776796470836774495817057769559,20991079307323585645392306662954516002637818511558507082185291040879006131400722428062447151724241946331838639729185325684826,206045106079863439670147300489048037467,10691527065739337668168565762784531091430911583823256098909,186104251976621769614739479548425148511,5578376004366511061465416290037420018021007538580801163133067754218133215527385929932533847630732284194879735068539066465,265862476172014913714006429475520649315,227315350279731086245170045999448266853,34401432877147376757435356195068007,354245183993957793293813470082250152041,180786690570106061398862620982075693162,41468604950067456088175,455767690506018993347860594,2703702151933648721566110947443,170161630516349590461506159492251129975,4912455596463262281318677256312,7798464258163324787593984848095877076867001360701382361755687018977726790020328480089906389802314338790381690,7552976174660364912564403182263224806568370985550567708860,36348583901434320983144962203850947,568964344695422245558267990737414750227853754216724043856029053054172845236393910994333333328076134783215,186104252313359598467265745456709966064,29856964829951874587979611712690418,3723874771756449886640411515124,3724019842854803661932585556213,253903156490171148372711856178913319159,204715715834672573900997489475398572280,41216362200273177273388949485033721,29857420400348812579478538015906042,30506011848043777960030392468412667,2430960849251397400700777891566217050720953345262161787882689596080808205312170330,99639967481854775206109203851665576117731502256989027680393607,253903156331714823934947451486569699743,22068687851210498055109441380161952,1481023850745009971775362352316112852752801,3723877190198438969444136556962,206045106109543777467506034965490145699,30506011845625926320768148233296292,3723874771756359746468746926509,1484768762309598666152902183735459308652859624858589617,5877966123618708124673483716254079953046857996860332274122132233689522,335721701389869101449691377195518553164535678280603791205325380029,37484250250168539914656309943146943,40891873363220765341790489160718784,30506011848043778122126993704917442,69453588510943374288049840333583928756781974890274217140871542783851136871429498606910299693950015940,1377619888455650714951575841699042837567944,2015838969569626086416049218305826783841277692180904660097617931633166651708512713,297767842154864438560044946779058641355,26286993318060046896767398479763916,981873342138933371907235151074264588857644951395211725,2562385144524212986983048674317560814331731251191932999083611106073885727251073656784718653818880281618145330241487346126,10750184341133553164647787230311146609819032020,180786690877146625427060645504041392597,204715715923878001794837172006498736598,180786691213873569667601768049503640023,1393964740505998214486856686663510505855450,4660951429520617020326446469809388493021230361287321112650272873850209723581301243420913164652069491056941554,21156353388898712421744934426974237947997979265071236213114196365487921377899017477278298912116103327922408422528692995070460,7405832655303098032860191580090577586179988845245466155519]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 200061912605929537202353462971370314105432617745461683565933176645969128603355598488617683631525518018052155519379894344018854018922696276176068957951997557489521108045583605321126493245263750225313975828637296523889187599873017022667632996257415288064945843067415762881451058329425432472792622206778588536073420486199173527137945603050337229545212791230636888544529687390572238580266210850935831043189294104235970684311735487729889242811158157185964956076021719259938565365863004689665805061981055617994786982723960780496877405834269717779490514889500326410338929614991455032475435112042133917144927916604644756520102119992268007847192667943744181073499639230470060676442838539911091922675961249109372962494950837628133895953098128824253990766082063367842434607976829193276447968219736315117981091271999212517013798027717007514998462566843299495139185481406327713949382444936746859844369030455744581998442784605285831262471029220353289727701843641040222386252754502018067850575442136660160228131097275525779374394024527015021451583402099527700169327399240957353338250838125261159488041581525383267836393356745028258401807310491306208923183120281347260138404120097273659591709328950288481910331469808644039439074119709380822707845900503157126789474032515533799312968797597712389984219327595763494775131922728526434092027201212948897481654352942647958411373725726746758744931722686650735634257364943367124614072274452842951842272409771678994802436634456805423742778797686759307983652194830063514597399502866574326011976107874372358164258122005958564466498552193744038837047008553093493678188722394122483183476290263951040619434088080307140710069561771341776330540475091870319528221373876204998077272230869601791105709501508540565690141454333032904240795541373554882906491811607797958864166537404991057087949078108978426893531660141037301963112800851187499352577626069114409877750676143481207579261058713822385838495354093061921362986580121112789160574968014181372142321351550652569323034940220618543068063301931313408609482216258222798183480030992965306177961074936907536589865125388321172359560277922126802584351497904798804811879350202220865784403802468437964716147654978582209593830625401701020821832601983149260653165283660441652644280763734218402546870714515214481067816660149373009755156727319971215414617690063641512425847560599410259113436191315745735895836205250306632887647832864667914331352584224398700723280758192265339972958405482650298404394604965572211755675448009676541050932663147735436139248889002967033253974330746415982228253123927119328930174271690072230875019609516346839903696697913352646099228901049172593964403216626799564200198575716206349587350847999344510133488990818829749252005490566283604814084690401887227532297572073008505268315856863296481635660548821863418419186500359808351025442075185173788500727644908145679045255574767811618396125741506813729974342430821264781327391850852481503425144179364285800829922228660548186402500406042502953651047012303604839164408870654530983583568377362613234347632058675074356020117712873380024294566250585194862786779663289355135116403659447130914685424220146278937476877872270941635395932541106258680159197115936124288058208276470145)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [30506011848043778176238367545793064,3724019843740301400874963180079,40891873363218994328232227413596760,4991683760158820860555331115610,38944762031595994230822947792099931,2902012441221918602205831558447426231933536,289791500624491549748080687735694301806,2308629781919647840565619933301245562067567,29856974723800044570442618959862391,227315350190566762419493051415436925561,4912455596463658604682418625146,40242836246231324739686416377223804,40242836246231324739686415571917437,2896650335486922270927977336381814061734526,119857585710319015125355296985217002404918193134207,265862475835275876673440246468148992646,11062503686205093260427672151650747025093368455,4753995645838190659735691205261,1034939117892732833146576800353329976493395757913975080180308139094146085636885258174581545614,4753999269073820598275452967568,30506011848043777960030401059363473,3248491284690277327364642052755,38944762046103104066176495039060629,204715715884220399208234942742804601494,40567305290751988882081101416897175,204715716399240931513455381269547981465,205433698443597817993273775345348508373395062150113488768789051408788067381194356017703539309804092182434795360309669501732688909971306420895,2989201167175623515244817310355978806434467,200727545178482882498184913062997465764,679722789401884042333007096748586269201656316325202099311406777249873938736919610817848958194141050688963265750473382,85178064444127090759227918082405688099050111331610770401401512,186104251986504738041974677508349729456,186104251956814728838563429157848750769,199140794345482287699605245233434311203093951683252,4753995645838190642141626112696,69145754588289803814383645336050527677071550299253811763232866875745790601381295938457568498473456920791116520126,367551906770712188408509281501363378879,4536115777825355249546074102464,54455112777958980426433,27422946905149826026989546490665667,37159692092101738334143883918809796,19148456740462739592814643741039301,1426203646406363384273394834118,21905774902143333542426947486849735,23853123972658047144816119916894920,23853123972656866553195402505591497,36835133924361464071286379633547978,36672854840491326993900825301064395,3644649027684030461684249828045,36347989618887069755918813199604431,3644649027684030448490648083152,36348613544293647046421249882331857,4912451969686361943163406818002,36672854840491326993900826643241683,5159836853209985630387390552788,41216362206318249093302270859582165,32453915507237153225034192329906902,5199430377267353556949168986839,5239044458524485725745940962008,32453905642403350847595833983245017,5120204632899912386988392815322,5397713584015876623325587446491,5397684562711358952885683886812,4991680133381109799695511460574,29856974740725743968868964479965919,3723877189607998975727633210080,3723877190198438934259764468449,3723877190198438927662693784290,34400957528725801118401359754042083,265863855375866753692341680591165987556,20445897001630270464141534842559205,312791155355780816750305390406527007161434015032444385308584195193155092405656514781173604933058986530006985506659046,312791155392476794605545727123389509599737448168201349481073524632575088437569965266041883497105150229668680458935015,30506011848043777959997407119579880,180786690887050145741343654714395564777,265862476172011286936547585587996531434,204715715923878000761675388690687990507,16414829489969284127477428128339126327112669932,20991059103942353009570121837981256172771944262467012047651060647424616932271370400268518090243358949424468268140689696594669,1377018814961397311337922372282001047773227418799971054,1484759985806680734566151157740958848232116842340293359,1377018815095212671564847581162046185396555404418620144,680954102095521369807790074467458498293580021026378168784749953376332771940704882106546664157835605859693244258032369,204621648525601571337586618223614160771671452457714,45615444409196696627545047985152428444725024175308420929460544232871586330008820904716551027442352041219238583566860606872307,1341079759840499971006083886958106937775303147144092404,44708187053592298375647662783231651018097981860922717264789966849212277298943142023850157354101778570255537252229949335640821,1287211731689061386545984753071077159515751818330381046,1341079759528382104999911124495221279551628607582903031,41657524977319448158416254658033963592196535982840,45367528243376085886427193609243599768169766739834019842950793558584310068775897274259025465752666247962064338960162431802105,32886730854124797821054468377034102546341315058426,379773847114225313501139136626333666601158882735362302870954285849319394828919825390625549478738671871639667166003417726454962940,4287251065624110573453102561147426436837430332026916365091743960789820809858053515818076714892529372306957491606233651965,904032306555553959089378686600246694100966922827078399,4277164151736871524390077715798976034298617049206127077783896878895702725649084185163199077598383732402981140845798988544,1676260544721728074391595157167801099542558120644516609,904032306555553959086863776766251526758219632680901378,246074092965042246876959133093972996074374718283801838390822501420063751510788,22342708099565453941660230187277626966688967790334975346315609527747438242948569996037,116206172975351285749495274169052813320841785852617940810313194566375252434130621137551865044130700038,55635704398676391729927,330041766593454182076881672,27422946905149825990960749471701769,26773830569670458128924066040617738,43893452080509369971880380652952331,45516044799233774060102301738179340,5538237673630682003736393752207084129766338981408422724672330664728237655963519360442565165339629331714560125206534396685,36175689439178211602841282442540258445528613886734,168090530201500326967235255770181145508164921727759,13069576964273974769410437655799813804353867091960876079888,13069576964273974769410437655799813804353867107354575739665,1402442516913287313549248910872735329414217268344027125935476750317402852104590381981977908795102642602352920226871264264047948366292628042521362,69145754588289803814383651304293511253949550554337533329300644717071743961407773528841882102377482525660279839507,99641144869444530943435627170890987099640912326306342233447193,244588337076039802588686061849445571354,297767842471780716280275107762575252251,43243127347495326245836810394770205,1405491843901157761676772523971177047351471766835537117750557662211717689072928171377100348429486972111487925540668642631233321968745092107836204,101212265261,92604267882445337865353740471569848608391198218013265295940422,265865153430275555696502343447651556168,244588255886965757657746647278043044681,5031294213900246060768500816715,107070290097563491870541176539561944367597178729644164179401645,8458991859568465382937403942706468328401220651408517451439788404902334448453722499215755828254890689155931084,69453655358316969602102054883399531529884539445301700257667396359857327939727806441571621998828821469,186104251986503528821133269484504783838,168450553170612655880670087024956650243839261580260,186104252313359593744520944820638882790,306413665857599638185580020290856066024,7098973472619063847516019124209977462326671701338565697378530520922037326487075070501750314460701819466076694768284035539144010501744281201853703910490621713407]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 114851291814109880217709711138758848460457600651410337964424709958010068920040505090634629525365434461375070617147268694812121503734956097101706947765698531539352355207743477841482611077192546901246274392197915029788029774299746429133702226029989095556639241959940344355966688142468066588356266220506311407063124657789448351421320260187526184064635556821274612463260201441069431982154993277907299986133603405564612985749441153222100704011125609520022705665119710498074048389060511974622587463437082374773798896820010899646856335280710729250263126904375033818674254236984451400941813703397431676740005261431052695204303789240207721391287474343519267560242022365408420249130677656032223823569214381411519442965165446136790385036916274371651906714872551365805974102154863592512968523323899269740359699452759843204059463093696673343380090037636641967824189753496497890422766859430212977353471011595339156217450923944167661580096326665136113719535819447288641334035275331901209239682428783652838584637485862261505779884395488575933471540779760570061220116133777306737775181340936213112646668723583897643667248288336125029105683486966501479034357267365667273780444054282305278578867694343275574644997425089993791131902516746287232704940825853166429869792925833922591910295731448479385927427765505418016739968656007059815265918290495902500412690071336395660836192658681097522140882749390528268536945914544192499365476246480821409796668731182739791010577503025207714092373290289990033779159984451212713411107835728631951370348545734328772091377661188789108409143282708671923892924962825919893812865038439609099015540661334961288945850600011183223106919927241258257233768909311152767867359981071561002704658822543829126878653025579319431353512031159993660597940788966569585971731705650069895345241661968039604601296439665939758419542679474772639327885999496462607529725616706966909558071389535067774717836481946914454754951293202264156020105282430906318852523274527346577404594636942139389010854195296396310327820726838156880360752310544345512821408520844121757704446213382142552282548315245739752418456620776802331374774007883129653377741373367617100478042253562763892091102176654282339209559146772970565611913040994609249594942723900210997711130356626638829892600076117072816488255547970020388426953322065737908059289750316811162870807140157544117934530761403289005924092606548105904588000275433505040417023758935916082963945602557045134424183191699222796637505504829523746180874688041881089204791301500246109626104537615397320106884657947848394681282651924629983082666746632221422088047154897236016116659631377248048934311359827493209381443559601000476622199359025877724345229701564857745284727936122906141178611857713778151556130529751990178955632494422947716225106583946909744518650066501859167920557078314455375840736056913081311696182954685827805916685986399278143214633426785812735666208378521206141045070474104232127058284407669647566067146997672302299313950781590296223926959213068284151707339451758962404758389385662106168481426789700648624886674566513076997367516488750198288249518402093473750601102968056066239967003281764515930522334385004215217491092773864731485100988070152572096851108622171932751391279903481981401426412046417666079973964321741174522282099632318922742885111266571919257080977285314511639363112399628504140708466016683543606113344943848200332866777779584)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [122050105807928846778535973530233553192811432615053,106068602172766882187218953805131070917813460286349190965304507,38944762041269762133106604014312669,20562664702903630609590311670538399293531135207,8458991859568465382937403942706468328401220651408517451439786942954556987674592578749617174104900572983434495,63583038065827956744964787890786264568128191339783,38944613459447138651717396495080719,41216362199064251453774320310328621,38944762012252443301253734980394298,101210955103,68034871043662418517369,6214667609585516911570777775811085694099396694762109524919628833005007,567673334280923078536009726104502161605542949488968709309428542232781250141113425237075943998041276615318528359243256,2989201167175623515244817310384571209031161,12163264550476443592781749571952726672021913329061925559807]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 76300903953480866506302284551230311284056209644484725410489667301419149151061707039571324906836670239256024500380174700420864661061249106184669444512801418972793421204118619966124074903557608946366817927712271382400478084867594201654666961350086242634719841382252419295774056996723920872977867343792392186323466418997257334335601866484218970911735569491070724355141351291011051854678571384724187396390582445999188306767535032328467296298216035738298174124377512515026545437141246101319958247101534983159037783164850394761421276195051591210383467090094645773871139206910899787012045792447816189544754545203769343329950653075290029018987671643304048026639203605337693179757109569200367996034930880371023838608862033844894019076342275941055156121487201074093411417621039057872174295770236799187794644674097121666539156621168944215643606045951037454136385409890090121765478378931535642271714146236941296969639794042433109593803478511244255026414484656688159111427711925645558096779098999953444132395327183584591769488123103488102441218855576232699468946984336460104442353455632207970963197712066239614857919446444104734043085291210441757211415426777232620964589556709724864174118358751674515476541683235575633524940929454521848869343327029689550873085325261388208154561512661060558119587145386414503514501500217773566454506034595630825775127917994708968427298368062123180957964832834587971251943480809355883825803313591676263172681498154207999359786931439595749916231047717610951204041720696160845200548471572175423629183645434450831326013969217301130809042313927867996494608798295510658320604440863953385297179616558125313804960365812414864133522660239100924005843307574183983319631306007789391505963894292312655272774019713235119307724404344665580641145285970008912826895747155362274587696968021314175719735118249540663682728890317665944375421575529739251981533697674483595781061909845018040665773836591529699123038970987329106987683723104704925083158988478071941499018149968456505834348882565022576001825299952306367405045429622826323188198918149686750468524510274919549522660101897093052788402997551776157694026379558070797710134483323513436849284145931278609544566836002516885107691602577552157293104314458842621723044675980701425332063282832746968338784050823450597576054179343448508026583979021879212424848381732350955726352659018416950888293481063942934773345886837047704724374561507363673376591904279678488149678907462901055481693643264193090053089089999511677501014912320669595501871879938346768087814631431704254771407358799842774508856887631476488419901732019518872118878467088033997948097067183007667005640040631324540384958396541838364247415634514462068495169660564800717078741768402801016860184469021310174812063757944820964130128283837124454841031269408118963617726252057445164825159664600)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [20562681030476284770780272601142349350667853315,337661314198559789241491974128918994437,102823140956,297766625527204496294479848006830005853,244591987919674398055284646012853329502,244591987919674398055284643804702350943,8478221260739914251328528069418643010952535500647858023617039056712194372090951829891543614987874,180786691213895330479694563797010488931,194765655120271648196706815903128388923806323940968,194750936535881156862761511874672274102826211319404,126048801236874839409171534191082109464933056939660817774680295060934214711578573989485881699348881005,2703749302401941072917420940914,23059569502703561583224357057891538744301952628,76360514105272758267020817682276561537227964831354766586055025906760349379742032800135922422592779621110034570869,69453588510943374591695604455589821573019118515636346859058653510546166204437367662683453120281943670,8478221253777267206093353429178286456869596906244121510996902325440359886765686517612449368219271,492563259969010266074347863476289587102210772677227458292133385861055725510456690599686138917526689013364184974466696,82955771529,69453588510943374834455109046694073072880771143931506082082754797074967187069302771483512908711829130,2896563935017990779398043879188531699064459,186104251986504738042100789293032382093,72151925796941502243122447248986808282918485628331535436570902707825268433507470357892311256388533724636214566542,72151925796942049122553237875042776417424505493131492975070350533348721525658910480426386641028785633895494295183,8478221253777267406212842340770241891237685323772628371718058612699282247093427641345082638048912,69453588567981377546883324561313858125911431893379414143472618531830531353190007027195372003104235153,8478221253777267495152022383395078369861161590289506094390650896973639232275551307923108057423506,8478229413857051953381595073121217523254347887370558686696762836741035361426445001864443959811731,8478221253777267495146594629212079173200681700367223848710028866442437330836201733672737129471636,8478221253777267495142976126423413042093695107085702351589614179421636063209968684172489844170389,8478221253777267406190225704435661702976956542586652314200834682110261474172215702034522900110998,8478221260740521350193210043284442881443450304544321969454459635597782831024498188494539977760407,8478229413857659052235421538621019000424302911422458141172939354564220017481292211966698466680472,69453588567981377546883301944677523545723171164598228167415101307899942332417085815256061443366297241,8478221253777267406207414586587242694577205433850346126037436582168080345654078067094711710097050,8440643870640544810857946681560525351118033471745018564997239950220224606617557032291422812888414856788680347,69145754588289803814383651304293615011803580364638188632612357876215051451876181384260006043213465624667599511196,69453588510943375198779652274263702149408118140173909639371187523583334815134040684980852559362236061,69453588551685089736296360577197762790590602134861057785879319460277598910269633820557255389915225758,69453588543536945830854666520167344725853569888087399845779044551472623167472754626232818401024253599,8478221253777267206093353429178286456065931724685395539452051410850303345929081822113413449490080,8478221253777267206093353429205251341456490298383531482090686458964029256602751610393086755184289,69145754588289803814383651303929364594511256163840789525082948081219600169553905224025291216387421071191622917794,69145754588289803814383651304293659475965847494057231283870601212371667107550292990236597194925724663309381246627,8478221258750742737331007042395184023379461064415836764555305730955613970349425474373105173503652,8478221258751106987748299366595981422486990474210832215837628007115848685176251518926581150097061,69453588519092514114796363894924684046701720217336520682926473247696800596727587967239488914113797798,69453588519092514114885292219458942884787022733823192996157784595920012549909891391757566197677268647,9321347339728346045440389003089810923978643534404372012275131138318885434255891536237507254898369696131817128,60127351070439651250991016294667315859174659462166701388300951746028529502390699285143009269447855870353485176489,1030352034990300880231622228701093871877774877971625883478309117709416439504884732224072954506633136938666,8440643870641012066172685205703044284917319308986541080543048694367014781456550638467168275197751554966920875,69145754588289803814383647823031004607459352406381494256124720509178611526116270906988758942809245575575752515244,38014753283664960828738017883016169520775264988651862447962791516634229018441874728108805659616836264834442293109489334853293,8440643870640544810857946681516054856471023886972930080215661130984608206803664653481925192792750782257667759,8440643871188158495342800525410065491301016892634165788830161441705928713634092765887590057627607957265030832,8807603649746570026831110505928509234398898462137829894381956352281140692149446353992314044469981245994016433,9321351819491303499389703042298954028759003000505606639158049712913114535235684263243275851126830428772736690,7339764534965310485275301931690328194981920155509665356969913630352494215445783988799472222923828768324820659,9321347339728346045431934386565114985548162098298088098278421307244992252436247618794277301561436828965379764,10128658852009237443404006848006173038947159405724815672889096117395692372770659892929346851055265270110199477,60127351070435823495399717856244628863008247536732565526268489183768990585002306924155067993193341120075131887286,9101175952356189843936488241801692964044280485299923628229848179763204740886253291601441867808076436244373175,9101175952356189843933504302383234244522685959387990642168685346780340843283013059261983056910332924711247544,74556833401701907201527711676839654036935929954246783200916662219625220573323587271558552257861463138925197500089,171196596302891517767242298690519449391383943889631375427232041554173952773438865008837038326275329090892603322581310662804255188040521195194,568963797382029457682686297287965466680665872630343839548037060044261130546093543322678371049064452169403,4720988349533279114104324504562904629886238224105105301354880976476463930400514541148575411306462810782688535298732826300,334955235183432349224363921672242332608049918098468014317572734925165625835129293349904665269435581566769104832011965,4660955911744899035613330712246944158375964234843190084107085107056918024203574987484968544728887472011976382,8238815992981032291951626923834306123391844444539101928067482964240309504848338843549846116326759603623796415,4640544229083613867457790336778540844337302635767064549908720577789771004358725501321328841262050456063284012285538967232,69145754588292264538206777696487076497147272038333969185337301145984878503108331521372287194559878352496146620097,76360514105272758267000447322513216676365280374470672804444511222823690017235671395642378609595146254048200597186,69145754588289803814383651304232906608921526331171955448024122910382476238155802024220886905409124865754936745667,74556833401701907201503267245123640203900708605985870662984044598901229338315953586166299682264303098450996731588,69446368038885401280234701568249522514943099790011069194609180628119920692743013581023000951948727827894500433605,9101175952356189843931017564650987060292025917004284566169286837232527234363054987811060329084036119582056134,4640544229083613874177571375993149228990722603029176789614995361851442912167799246864306943052333136186722370394616078023,72151925796942049122553237874678274005787291450127914327368670863689601868475730598159328068091532608816722058952,81921826238579456574102425750099092784755222652631636297115120059307160765297061794240901890203765249328778682057,523346077346693185235974433724367319323409294792201198127587623021344851097508358112964531859429451718722583435255498,492563259969010266074314488678853322882173350463068559041548044747705498773904491355493915289689002436209722339204811,492563259969041623048118405487406864127900465317227789949033698211410016319308241496378686640644120681687777181540045,1137859782681682864387399245980472448335371854899017212885368769503360722395405389489223727459392714546894,69296061318070919954089334234818146296399101610169309386268824792626442451963088284278706855020791862384075579087,72151889094241677377785173861647273363918970521695063933723303107987388996979231657543181900034658964716344418000,38095932764207318035877796720114805772506684031806025279807716382279481425591171592415703624158902749888652236943491275529937,567673634949440044380132699926633120573168764413219666577672810888210574648528232209588128819004124734378666008616658,8807603649199690563447909375132459777430303145831208141805507612351968533541678423338242046951604718802149075,72151925796942049122610275877208740033442832048998191275817407688714445185594071032534571849661825402462250573524,2556650586013281571433690474895642055325121395943466449987813934839401464964181804270979395093092618577542700112483705174416032898773,13069576964274287034289060568319288050555597470766064574380,4650379954429028287060007187797532898768766886046898862119018490452366762894311386300614979049774951950099016072971788213,42594327971820173748910929312260022,126048801236874839409171534191082109464930445591779110953919874171333503019134634595921506796178612151,337644682622688423272246417401647570872,8458996339879036611015579768910923801592428558465308779304168029426569339417753470436760126412756250297212927]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 307482249760324467162910281882260205199257382682665197832717657652201551720967886418465802958270375593940721471740206327336779531911825879325887447143743393236622174832769297188077121373948337711799290208862171245481259685331029402790338148697110474097159027990917830061480631316196516800062463126387435126607704132782234370968032408650259333036073322768274959505582776620678628535659985083224923366983811858823343393125678905300212946284766192191048102417535177609195139890806802550473769560758208947198846096755218882440126912490986748104534359638352095123381961096208753339459639173896813215048506161905803769984616258345507236063818244847405714056841877933297848510396202753416068453264162080218545025399015098246123881218936634852203217486131949451669002408910653344281489399448132894310834505254563428144389502511490823804172247740081045172394736160831620760434159912102254142494708189703746762044955205424826712067699286059745018934948337190852060720093713463243960468377488436135211677744946485111324082623714457054691256602178938316498152165594266464814638639451759671187467433690888768654476863566568772661236298580984704274650819338926057296208095146010973567461765533279369458984554842319177123692723401637116117111696099431886583519836436732305704075904833290182324350869397051372289085977647379228548215219955105514636315489282046984234038460122364341835024508533004465450141753903639388923710522842106614364429714287189004712712185961661272952096860327581337973433354835741269122634302513776745416937194280960562099454097382659192937306411892138039575979413896064224431448728093968893121079350041820400940161897888971275896700938133937159475703370181732744863758880201452362908879763355871977344873841745777123316807693076637412418429390516935353138509433582994595901630795494863153812241514387177888494165754156049966497880407062660916063912292284912341099309186088679086320381969423165100115149409939625732226939725802010248652669368750643731724993603328492533358023993646008392419968072867056825202221902711960660488493078059130837032125157062617548871361323747098356337643406359616869732155426563733310734097738365897803605616485954820419299530458119838750957637324700977222492584612091845184152166018017958528568498637579324978145441548432093651117155475587223774551010728661779576377006931835684244512482165945496931644535750055770288984379362278447024050186912194526051759407210664630466220932501745161437910572506831192169573310830351082072802643629294304086470062375422434432894137823834280201818595496081134176591572298319419075125904598225375379938766177291115587826894542946158873977807392264897891720763389901993887656218222084879738648801261508762754735042381782869693231044056644973677959044100212316468427911597936289102176359920506271291865824102409379053111253359104554566015405203096836572174707665490885076006837190720011237163295906164587943503716668718583636593905930105943614553986631961843866437587239811303231711857601069109301078459158303294133884702316548608542291006483878407412451734166341084843454753182465248868042915135681444088177951169416061749754711992488420907068712061858247235580985199286473613975268431081156916450106340172155351207260)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [15386816557235698170064884544809827815543267281158106025750826036725781319446027183198402471108624,297767842471780714951839303084682518545,26472006130879286963750872883329520629010784364118683235152494129367530901331235348498,4650382417505776125182916059228403262841072699476149147162887684762857630574115018781115250612490674047628694770057060439,455006387322800499140527227770466373234713213219741787,24989711416489013764852949767594077,2052702877929124645903210152585007542149216,281815159004974887521045105129060311138,30506001937268728167679700815880291,180786691213895330036846605238414876781,218001829811303611266365055059135570040,92609025050954533698669021624431571736183235344552913423474815,22717804271320576536519529317277845,30506011848043777960030401059266741,567673334280898441343845831369265319775043808115157543625674994239586935114807021200562661974318971968680242966536388,253903155390880393487528392232583798985,126052639350814161531892062878495122275127190334751637067239201032863757874724531170691047896568144087,1481023850745019858370272204675566182572315,168449483061558067965944279370510290547683286982946,99752125782009489842670684273282452564096319594797,250145620564794773887875760170675366671200528378509032586146324845,343611197768401637835107399367546478958,337661314079698200886184274590118355313,74556833401701907201503267245123454931129843379306419340989161336062496505529756627510413210634231855383924810120,194765655289041067391732647235656595906516509368739,1032591779732478684439933208093345303344833979385443911641303507321697176046144056054053840190493060866480,43165533312987667195740537331229106,4650379954429028287052898322544357799070152681223265162862402420442879137590437013021743021354775257222705488342798148039,297766625527204495851613866253631889865,30506011848043777960028193713594826,4650379954730082140912480916096450087154986684121883434540753836011499597267008337219297525644530827925428218310753886690,69296061313584868416978393831019964800330291408647077521321872867813744820243961252026230310554619650247477010931,2902043015006858920478950792978763824210421,1032591779732478684439933208093344640736718438413242849566228242297705336867892201421839700097527204389371,69296061313588696172671548544532887609525864269072848452269677743156562377402931400265952953836218358592906043902,306416910775639629954336786759538745855]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 894312642784044327217479263234575009156637736172800807861148984456896990778983542863955214835353369889853452744814994847862384689378993304545623027287698551674219928890641029214888853590070425004324665352874876206740791521968450083842708959441525132885508992083877253077340953910218380386140221136582063356896111315458668919983065637147692751717062702209093865398902414243921697043836756127155526572335050327964684570289818382169293604778949165057666031230842573654725259080575883595372015287394174278219353021302765099747216281607058277830120921804751695305153218252971461580915683380661597321909840839994430668700315615762568645102752615450992334340118745264161367080886338284946119582465891287977677409271101044607989919237009250887930248360279731155706936558960033946967522470968145023441052451994830635492712476736422077224526480919420774520091262299917341368904900381230742903651481143389394667631277875471219683125157228669066701523891023065203358942844326499456340245580622539059441247148082232888915266443654466617255614658137870597406822262419079180327584698047980511528130014368709317133057748340597902978307680358539740841755698593620120466991476768907118382576739557015942970792020886237606335653924260163270475660883710510831635394562112457920258658187639829584546308691548807009892540779972664036600328221186235199764539011831268788683408518628452118178155872120462166038287880172737056677503531174134555793032345965029973549326370547329443975829262043102251498344486390715969469970424285647697225442699820386534952651108957165348988782159730664370147838911970143337186535722402165814525397393416236790278204429232544705704483246739283501455107585360557446856703432637949732466976310648836784963418616256113406353989776671353363926413875270929055891585195406461843132482838733861321687337633997103971576690533754644670349216527776868062788693405245452058288053040790562620623028983957504981752503138721224689387965068058309648145573083774370574895638503219948372434284548763419018771061230900036477571501498605934532614155646477882090146653549346813343896418713641001906047219405128925380340887446946516169381050187650519909414521457220075335037788765454294987719639400847591644225900166327897328295268415268649746853244559099796546875503920741585258683274748787362273802756396694254166652790758965791448203590816706669890895008418156882511399036335753101229350090447615183906239634776241787394325076095547207589421917611426570690851286488523688396695104538872297889561533371682913103977711105765884808941961846748465704791436643276455786847759772638960639118886487550020254081044593691104336031752036064837422160815763884714693946664619064290572352016802150375615358479481731766484223958240385993897771463852858091666851890813395252138415630271456011769479771940152856224478996453368635815903391828939211788427986282908089097674110977866807976703881630337841371310458394762315704797526429492031921873100084)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [29856964829951874786137994779206230,4413967334100946643809247234705998943927807307226825204329,3941850151993125098955074544309,40242806535669791468611287131792054,2069001871613459173593639282693170227159735,366249468343028108293305653520233685140259164727915311429825994197858685378771197408955392843086712322136415453031794503361602232,343611846874858987872655140025574597307,10691527065739337668168565762784534715699559190490752754364,30506001937269170889537469845119704,7413156490676992773652318755940502629709407673698872915928472617934231409906986774494326854642909009978434363,32454083870705731396463146419364669,74556833401701907201503267245123647614594419794222377771527085154927331947594972187162398207549679604891293688638,40891873363220765539926882532467520,265863855375867962913309200400767263553,40242766921588977184368063338160962,1481023850745019897055898432343699773170499,2880264943523918858817294818103130658677572,1137859782681682866874015428019454666015509686439887682907371609976551681072778233256695443795991976846174,297767842471780715985055144992405726047,186104251986525289929022537142123078500,2562387610757053458006655055005471933830448801083706604300394672029483917570864515647919992269634512598558754819862012773,366309541181893057318069096,16815589504900396403865275542078612630493307756,13515079215517864178917989237726655127608206193,35569520300643413926770,73348596419527750460275,156867321842132405853503949265734345589,291385510537071221578343286,2756288219525770855996218726146385040685601230839828028135842454408457717033494199152101495139464007352311193047460589081884142707581,568963797081648130125786848845408986674311605744029642913021276348422611932938593754537443152330267665278,4660951428153585317336566572445591131456059392874769610220673837556902007223362886269986025866303530950828927,4660951428153585317342534815532925863486124777251638989711674306817752502108808688707530765875007407433819008,4660951428153585317342534451282508571161923979852531460301879311366470179832648453992703939830453931457225601,4660951428153585317342534815577390025753254196294290247955010463433408176220414665298682478134046049215554434,69453588510943375198779639609503941817949243687097424314131266072178762010697348869307601693863682947,568963797548903444864310991364342785960148847266545188721765423138597450926544769499999752489028445905796,4660951428153585317339053552922521519258166520557262502074307270377826742198331417460430361654958315586823045,4660951428153585317342534815429168009456314476596335677998515163510262033700953270583589929891908400114148230,4035078225666389002887671131834730641995718205692339095485788355896022353972343160426059333207386097947601670646232359815,568963797081648130125786804374914339664726833655544861334202040732022798040559784256917347488255736652680,568964344695332614979630698385549169657732494891253475834512762052529628468672189921782182345430744015753,563979396199995419810574585628882651112539277053550291129546505794808547213979721184847086802790201895500147008316299,4660951430614309140468927008994411207177798473032191714654944076644803734258945800988682112287735235980927884,4660951428153585317342534754824522981432091311018454401476708474242538781729448649588392961534248494771053453,563979396200002139591613800237267304532506539165789997404330567466716356287725264162948877085470325333858256085427086,11630828274862150793771583173844306615488842274553498731752585901242478200717063580842680096655671962906459193227934623690346230163022743,4559597732152700545579697946860052671864760792368080814665671760885432731064729513034650044150491696907492435863569277850,5467050308832397432784811926427,72151925796941501508868752523511336287827645852471529337255450626978985667223430886059407716042681469967116903325,281706282326372000420471711,21156353386434583710340977828824315826343295915310355977223229263761932346159486838191687820161549533628064993277403407164324,11630828274861489636933657062512172691229988396580912187079206939171701598397991248077992890897671156760873461501405833384892730322297770,38944762012252443229207136328721323,250576191337165234797173398032475235246,1486422505706690099261426303436771876250543,119640905472252873503725667223316767664,1408686131614124153510187589919611866983722406926854688451067443800411108625253018541248727990330422408592062389278383163750146483125,8825951638126876824807568609765358296648244346778899034452648605638929826611791652642835656751488059809309623,9119519460973605978293753684364025425070204665392439018291059977080455954751117708075798031549584147688301497,568963797382029457683414894461568360529335263256437666437713442307799191127077848858102454913785328149435,8238815992433418517820278520634708218612299694160727163195929786395598862653167678020354630346642157176202176,20122537347257945199905438701462466,38182514079275920793137077038027227804915350667282490647059878567958496030355855715303871195879427203151243092933,4660951425692861351607211701140908204345369135197116256343452203187337161361387059028443591121982060302017480,568963797081648116696480832371690743488949963533854809053523886623117979226696424014242585626654068024267,1372155425592685787500090389076367903335378,689573591619530982219206095877467499012036357069297765549946198483903790581576877107711476681766754009843753921127384,1329276535356177630236017760756327426458756418695586406746125813513057378489962731715975193733764066349084338698507688479203119988965587476915168,780531672905034324851626232684959316248488998778361356932277691304303978544018152408911064317028433650976829633703034893235424161087246483694591]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 12763221211264594701590139957633902183847797481184820954980626452784705379342662454522167130738584981981902850027105409389054434959204162977021412645597889805373620241720333637208408195533317916742807718623959284810718247759411542214698263905043471838861207937682934821582752629643610802762937764484949295003632206090338230575835080517933756277028667084106253143119703381982810134863335176531551265135472937069114035161876396245557072366808699979622749460827398325387645389869783717255038005316979050962477945856115237630615497427487267897274403190521094118035558358607570073891594184808744641009927769999792060154314663427375864319534070166631423505073253013038231209127606496274012299734315156051676820740628418092753885973349044307570388997545970418798393033935974478898334645070106786093116368333890997936512546428474330058528376104569273087662413123489646566519785044081568007198700775866232316180359407064254341242188157254055838516558597682617267505190470789519458703037567487497395993548335253213442903915096760876901176848477686312173518258063789503770636396675688949391851174491256437813696194576766836443392929158715076534374905712678459539782510306292991803757623173878899982193998022359489116828434598506469582739589340949492761579040946970968518816223020432016909773991255157960705836936704030476291889915248761797604220159662971915974335784402347667389049796787411337670878436059616294792566549344737870049253207215398355583180880480497143389137952129680456542639188801533930791458177080576350694298904344853821451405726600562625501708386473352217581808344151414898178333197206903942757863781922429935304755490050203239106282029354599187946296571631759773097926802453055188004987957366511753478939873266112477540325312335565621185993877406749289659249345933145422604836692520757582667254630322760871025771269008349876705965394562399518453659204808751127281801044082605354041301241052918996276304524460221857069198363927511907588443073984096579162518020147807303848035998955756497154494130280032678817492451998088690042296461555721323485892988749961729265215909644055449309453277708937331277543459462248962278423599116317491642521268557827968565968282864668006114898955907517207682416101846018024530297225300827505823380212506479836641583579156275915345887079245834569114340361904676550283065412845580367725033625445577518781877093018316037871876574220431705848017069033772900571512438353404189499975449220541585187396790155817166091327455317932724900384512647889322059362718192631687440411244563457085664511838443476154683812633385127587110787040843375307783615625726376034350824935359265168653469378108184371767654537976574968363229340382260079122669072069278669535301126032329803678507898132559780920774462446555176944926254606455342986149723903250954362190366470916254252921487463307356836904500323540100418120689902915098526219600385669859712826846281854913856197362177106405733083132534237298123214149086427969376478750325705816867089097056030214535809717388057815072506643118611889711120864525169343788854092849710146602214018935696)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [269415041646639487052476478322663701749358368716334081,3654453400288962649792826156144,16458891953818143569227199245614054489710503030,377089877299408622690756171686532550528305087628718280233857564623620658065859909449094207194689060572960632091525971195073766566,5618723658711784146805758544751913010945304183958192021100121887591557732282574534269465521081798229332374596243016492199,4660951425692861481995916785674045660800607026289724225781123625969786692182177109116557949794872768166208680,9318614553301164793293493489486415025405642279822629381289,8807608129509460633406829899174347901211495069302629617503939527638739305763325220707156161507515965569606827,1137859782681682855932782573056184789029124213173890167777225813063005384994998852861118633077953739728045,5124615113584067696737406779035934641404308810476148997906691863671881015201499729718884606693992692258456565577318245550,20991059103942352899450828562757321843427180452177911136360486847112236884783654211331880837897122347811538040872688649610424,40242836246231324793692236832842937,1220730338142261620178024610361504886625872738296699245676668366239021021629071344468316194710442177832122,1005714842826414294133696355622594390062510893961456608337335376956062816481662648951603499608076842017980,343907098709855287348382622319271229088689929860689573588071563930456625679182099803668965509871357174010984365150851468561065172,51428197111848806654603004057478685312015287035576959405139197,4660951430341269922642847785556106772832059203602056357455999946522437644902328271737676545858806910728381737,471367083891436253451781467184116011066849644980015160341868020461088064775487,19472896006714202263328637526123888,8825951638127611078502792015557821848754282199842497931946525775551174086056570638435992161274473909084857716,568963797081648130125786700610726936068843580474506896346382462856796056294737494478575888207673766815094,304680891188065929563776376,1372178022468614138323484671484165569652090,76360514105272758266931187104367829310020734132028346420885417388987828408387441190295324004528038135649391453563,38182514079275921026781029451579404524851480202995113778752965418821476881208483301564282198461405053163527054718,676028851321005657445354193301458160675392960947728736697801610132519930132477721671756590562302679745344082133755264,5546274849882225553863759472001,11630828275539237178151174236002278565433723865232330021160214432224082894245208122712217987774968054287967767768427765724174984415389070,3654655306988344917686420809105,19473212919364259627055729905280403,38182550829008197893448694104021805451203917647383544539548496222405574121506969779448183168448301552622765188502,38483182627592176467223243029064142269686407951037581277857763830592194805760374873873349273554388854513122518426,6780118074549624851230449842979137151347828129,356903071761135192403415331643026679203,252567355884477956602740941975022904741,89998927832279151373718771348941664244800561526217110967297447,30506011845625926320794541882058153,37352224621794922869388885580410536809154135006226137337342009137438051007923319646222545022916556856889280214679012771997098,24989711411647997950219589423769005,38182514092714936693026619702650803312699266619336815965050447911558286709674617655456656528995779998104569357742,25151990495518135063633940775216559,26611719862572986467047950613259699,19472915811336388335931462571828663,38182514108393149888271249177038596149746659164175098207756465583335991159781128337247791886305894103578369435066,1306825201911333909670127491550978285020606,186104252313355969918919470493068731839,1306825201748797296795413794924318455014850,140912934930180958468654495019331003845,5198769694665740982393991334899351503226547073035150665165,222052668814844856636540470775496899987169355909589250025704842649784761568233531308261986413001296082184799503561615624340874706,1306821211143746760271351067943078090810836,1350377354109706111757177282031937965827542,4414042169926910763359783023803712825947838558198741181922,40288013329350044788195,3114405128404368115794575498843794367600107594268675483108,2814900155290158384584053951477485707273701,12132547385307178685761299984929150615064684007,38182514079275920993406232015375892890311320077562095172673942222831352608064475077540606793296074448315521017322,72151925796942049122553237874678518589438470104097586758997900182327167634057615719195573288917364573979220747755,40891873363218994328232229829518828,20991079307321330952694495772689380138411288960095259565706294616359520130124711533600062111211255960231132039987877841577455,171958921685576343164748569523023559033584815891377416515250092253671325918151772230591471789024379655685445953978769895927686643,517868495836880282232735589411899522508970460566365687,517874707977096947747560978147341172286931643719067128,19262634879964948787373408794890624621818730392115720805425086141007713075276655702386194073697785931539996551189458778871822972834915839]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 226580972124530700640963542552799251452263819263100506940666485591332649058172402235187980232911334997808249781575575526535195780028226822101369632685072997163968700702928721550532178388986742803071117779548670292278715925647686358725183026847695274163608488105979742457452692564291567469543126867788159269040278242619446915416917884729007635395472142238171137425785375215648826614486408666428015658486978523715703265826145933065825267539470665560723741330665406100825027510503671963561203776963858945683596910051016129397374045496345644553946357110954226435618438983974910508195608748985626433057645522950586656813676284637072384137501721130587986263726971055914855212362426823550717703488328398654754804017784611450073029760417340784133660972906702331349763533807005313329966948409824294705130286864675116143957785678065536058961350849026875685382406216622538166731503633265021828276149355052694324395153651630243216945638956682095182866645076504574618984271866023960923501870574516623697332641492345775642476164027046121596572089468668850572443629163297979792898827900651127339131912330761241238376660769114292626659084358097077123171826920176594812821917716212024361339159039347633607033196859358375466027648813984135241420537356665113106183342943347091010215396521324031658983299321576924368408627570510135805395751745718371560900365286111536760665290727529995676289578183796723741389562522370813543916061339554801196691533168363923610912966590762007354287550069830109239907033433420400589342466552348571806941495809623527255039401588285278451753397526937924569926059030873530215682749451126279901231306492853339892190409507119372275713008767384535893381487704339844846626672437721452361125820724551959639148575478000441236711265821775144438251576396463772832464422944433841910866408178211756997170264142836796030245909659833159726258908113803509586341131312579642175317416233883762457153492344292520653994512178677712904674981732177428981066187885466650436285777443341811664697719870820872446604000603685286341571908843599763967826116155650494214634859669505194886858661473074997431567253949424396116920674750898265932384584073006344913889569882859926533357162181299157246684341050542992616453380900840055901261531840003650240287293003555552263403122354910143304391009136354969066818258490711666962836850204752234259262278060535472600342081319651828588421853490547183125012911468136324965445256178211296368917365880116090033276518940633347482649428861575831996546488734055073796783108526064105517287701279088116933926912233597165026881428061135102841224587487902551000288409780661306368308456115076795019700204418431732587135041870828849889416016981377410190406015839293325491567200834182007513818631977589913423252978752968137113214101540025861828333663658472508560649775518630040300827378963504311250924537522528597767923659638372367673593408100771209642436861941601883780559545045116168151658601448882971999372896104907967713290829889497654352234207605856452168095248134266815065910250)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2351395859370721287521168065782546950905606737318692150657296693839238604930770665704822148915908628770511357586761145441971395995136,69453588510943375259495458613023346519886197298262868455054769693607254247816451308599117417751356930,27106038673687116288640194186462023924215009266307281497278423175022553887398076705241493453032659691056912676670479318230531,1372159416197617485408487343968412563449350,690804603644631188882217803169679537334445883736676034034508282501293177864837646104036129259282415405290782432798222,16815589504899017190106285963388392193661183506,55542771900879329504920224891629203276757609850390,315254232103636854335303702957016579521581902726133253000045276420733532951278912383949111631313768978594657902634520,4697654129344914986046897244436526075370788561428863780655665125005420568974516598916215575551335877226636826,11539956790859495839522898011721790896969507347608479786706623794967130215251941568936790689460607978881667772808977094524426177698965035,173312846941672110506683628517698171305146625170137662864249719463264796493059894300692709334157001976738623559328203683806684734,22717804237470505995342924239611489,3723877190198438932060203427446,171958756310634253017945560246857293312936245607800447600615357334620524830677395295466846535047977897134023602025873376920315525,312791155337428343410952149676598033040441071084167761569990086609141260038745675500102572958223987517597406885684918,281815159430835933474880638420690151100,76360514105272758267020817682276613406656078538069571036355820920567025531665893258163155934055958315433604523709,1643335836148109815933864119924546194356001411655870156,2351395859370721287521168065782546950905565991128245550721457192581202357424557072926736419981065706038697979849744892462797055698665,1292694288860443195244611275289421372946311530236621525375463176567706548425997348474984568667907537688288041549016419297134732173646655026996982,1350381344877214032994620032922962027095802,1372159416197617485401403469984934924658429,184171508442856376156155194215159562690902852511490,371650791369749209911093546128651438553836307662098294131351035109790640902890210409976710393530823153000479845668516296669636388,9456566879094392948161203656666428779629422394,751328401830003919081732646544003107712585819937154914,51428099032134191237716069125703114200056705665362572599371623,315254232121984847911298947357585089482091280466440953209247990896269226747186034135794550406312969791761814659377001,287035627364585074915766453177707200374742664200869695376105890762461500599751363051875865514485504372040785727645546017754031986,51428099032134191237716069125703391537318068154271968574842739,95279745233217430963414415647392585096047905689433555667785892663460381002321703384581258410766063277872227803088878437161278778615653312372,421294367201745452838662246268561677563688620463981652942705436555,20991059110099217219643276487457154235882842979364395305288480665368227809453829682437286484638845000731152774965712686000021,9101175952356189876530555832862723225527909393315452143003150203302374121819166094292049912714186956864595862,38483182627597918234027904960762643019166998982458569395674261634600429258760012828496913336418608334331332110232,1292694288860454296077207439167078166504467233954798442888060610165366758556525302375088744560141969460818730461355584120979594492292754477000601,7798468738473829257928646917478589751704986428185560746078927653728483794233208414011254471929778790128003017,390692875667940375265567337868946577257299721078805207922789754084382428163910973700909140317066986120564007011718248983489756160955296770444628854597169449659168565247]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1076710504866864309360959151344279895739745786717832740567700460377138533551939055147803409601637080796038120710839562682930472200606052580036037022981091285534498818873227895620490974078777832322850421657269375184409752455377618847351134266191642281023030689671111357917925896290900035987890227153757013947907932595283914518581242170224006959474397633510815040381681456298491459824936530452145676912437769666827904859782018374318762736144734833246140877924509670474857238121360837445205260541461105659640560211227210634852232350939193425734485103509190077874773395778113882917419918208324725049078589231853067798151808448656134225214874035840764714434266136221412261067469973664757805736809938599547133513498822748893620763521204945310802652857687705468877206770444343569450902401682087738342131506999339092352975561315085827247955062743165263335198275666858016592935558702904227354753219320047772370592746054561206956794011426053918093526563929545733220657855960699749081354853231252245421507853050501679452598312469669037177282126645024843168661575440203157169892392332473124400029130544366240322216735936300345015789518286529157176242862553437592068757351463517802890249697780536509415237151039564583106712680560389703184337403674668267350280964077238231238957890691900834410754578468774361392997664346645275969682180407841060605688848402491143962118047857926756460871887871496342023217846671559242899605554902805039174939151984434968061909805639106787018442829779268804741702052943843965938327799459145750906519695027315977734369920287305537888481424439824555007917149734203098573232437609574726677479035663146286223855926381945240908826119726624635070373448537628294969457255082963451981438058796519504103192613058333591292394728504958039355753853623409011235564396836362925587025696498188157119531499399956788410583930359012457373136973237552217637030898105604969370422604213807426565613682268227052277432173122371226641965263125251392141536840219690941406276297627734143269248436071590901309099072263729902859107889778842956426534648455946531357883546136186604427810441227544943268866405398978176307143663675889752411693948996527479438660929586298891932998956589862213981097183344629079302052517367465592290390837911498384119691830528916304171307528119461190317279415126704388865746033319781016792570179123925604441348045167171051301254358303631870781426547971738913703380855635255910752036824066266031914553891910229516109860478486656688085555962609431551099226573765648711665111140411357539309325628108856443940612265329580790006337197734951764114796784311266965447722446700776990501523393625771230086791095421212074762392543003470735698966512806515702249587749242280591657654196870171009722326513742944378225273226420777059393910786968972888165081915167458945873997064306360303690198868774063811683719437428023416699542940111457420726379100428008720815143865260705336)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [30506011848043778176170189234284608,38483182627597918234027904961430479915031860480006177077403089594915372265358297394903815003978615721012404267075,315254232121984847911298947357585271644351585822660259830141956908350000440880975784151504067813508289220242909014087,9321351819491303499392189658480997534105168971001031242869673617624988244553137637671576114155042337141663816,38483182627593543565696194162545968097310418210215251801236016615448967962453548462730246694928598758689364617364,72151925796941501508868752523511388163588249867293611873803382839542078212280232848232414299598579390111016921354,38483182627598191473486359057531762126891172219327152014090507116893084745912648584016597076357073858120111991072,315254232121984847911298947357585089519144749022382135744790706099049357260232429228799530898939396674294016144157042,30506011848044368562052540487346585,4660951425692861371977570978788895998747228032527135803387208662645900908822603389056308554049483522839783836,3733735970368301969457898138014,9266303372396970555036846221663358989281184824699209010210265662801219018820780735792279218948632191627798944,7798464258163324787605920848670023347171383231631509091018208805593588378124150458627467344958151752232839586,17363545279048421071257150572767653,1372160748022058872905624163043311092279723,81921826238576995850267063714198750394191792372022423518972415841997614037052020921247936621888785620809308809644,186104251986542219170141813230673635757,3654552547998493698460839160242,140912934930235359540025060238331521463,346278497435313939672490394662661302712,167499928754901619341197543169636215229,38483182627596004389643719825328846725207434808700274134953633132316695715959779750299201586046854818534374091198,45948514295815562727652747820488204783630813258008443587981843667436611475335298223032400847595059401882859085146910720371137,6154882267792998118155888962715863578686179963680854452675,190364379786527528689797573576860951731489330014660,691534197289249224798902432059726754261447,20398331479387779908847010601078861125096470922421535398603085108849527583710203006175491269300742830343485291410191251271336766900120035,92483874418582815299837389325408553544999554124633095218849668330055320135548473839452586929589766263619093114253142228617078576867966087041606779775460,11988883342066487321830498108836992971665148425019672715064850908661286334617728188659966349081696012667369308792198953447329164652710286362100738552,913512694853654576515822563312871469503976622398728861112294076829159863392317818210500297717496498254029916950980641241874220032192911680143411293989218815]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 472149153610529893780645754071541026316220656225146695596717381704693417341680631272925707396698328123254672810069777737926447620190457024970011187385475557454204653809198252018818194284271818253245456398222228421827795837480502470930229333721334973923979840156005861705433224429686745898368871764695298082456532291714124851312222501019774752403705029476888676203049886638782122944697984493780643361981503431172878259756071859148058894494381177077101080690958102779124958519103545837871046193271577666226670227646110795828535198761061940756137083088985705304240369248800025586438416994052579189481166862269828735527643761565302520995635770666686616799812478583339925412208209040550704322530632786829456155998083931507857048031081064975445835594478726438053154735101606460754031326971793626613366293883506304215891418113973075622553711328647482268056409789197126449520404591993751032537254914246104245062163827387301942843003522658250717361374666666328877999722795234309063982676511913575706376513299660653427932252635853652316951236853520178487075598153271216002129575265953870028953091770374993893132346772537507920718064207450354683142312719601319586189349679225967214273093628464129951403190994424071959149821614842769910631446859463503728938414256991976999373356812333764476695077269331957242524659696080677345915144091217804502008545960289890962535001219221729118432610357440332484954330706618455857107056612806976909650954451505110369429434645494307708697977163616466639930138966273891433135332652540387905145028528130050478219439601405856248590180491656135521960863173858758402163217847740438547864714162616586295125147195834672948527939237595695713194443693989731479054364743462813911890970779449848821518920530558707543875673315982401249310103149753651462904618538693947778396613813799707553919011144881174033757481025998325426991453910794112708526872137919807335421497208249528428760833592912479761729992514844165651491767044146341121460432993780612078490630758052913035297742231025633889884017470927873751349377788871775444731531441200017867612750594065698074637354334390423182491875217861009221232828421100264518780269549129382916266750538905058409804686540919542843259465529668634660503150092734890999290084116721597777053725837028338926571447825815075778743945162379643676202311344400194026999622472651759087383717293330516818106995274269134800466844761733848419044761721473964686858154617466503334902731730347174503927817100858426154259732628260771340842486571618866882184846734834141658728763734570405382865562487923360800145832686043381130016319538150004854331030514967000384052142432167473968932562498143188510983720666017677640294385257446068553969390690299700796847584665297255291637373836463973602179430400063371455166882102318841448058219254498715450246452343475754530353371125079161208915311917488655289761732255037995315683517416997987967049172)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8807608129509460633406830324155377540086959470496112195501310367023272246250306963788029155672386663981623996,394963682029367339549091279941557334003490391063241621345790962472,7405832655303098032871490018054757833580408507662072032093,3654552547408017680333282257818,691534197045771148855967809246038168742811,119640662023906836391425387630265150412,2661936219202923936073720036434886097894438455604795024457342417071005118006626323019083980937886798311584331493489418098060021574617,20991059119949718768710536856366288945152285707048101034741177389553731352606933893755748540474844685842657641132287343045612,591068576128544783915002022472863475321232699062408300980730308422527780382256920672492961617210130959954080736324599,3724019857022065257724587551736,37159741618167118958475365855636474,1649450272689974648090857413611085660034862856328882651982711834743227595836884744760161488009034639163732064618947664060413744205657394913586175]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 295763323183465591802311901890190856907617248234204622727922706883793544103509032406246743970431060858057750616560493429651706791837667288539793337959536573248088528686543551208525169228019056733016217347631984874444633401605464705477747111297221587217138204831865948218039319098518126731427660143041341998203401313818888076861114006994737067082468610754313639995136223748487054155128558960377607942756068156846675100142550725709705377841079168822068319209211731688918986673725496770566566847983214651222643668106252675009972306762055291877969473543991083205392280597285839216042362433751597292558216928926331788726196205050951902506574390123208866204449155728655191763938775931290044655039286887773099551885116757457600183158270535236942694344683071593580509521685938933769456783191232350617511143833805255736432871688295750348576453568363679564364479153501654231070362794529860123712223128613519906020767333463810581985863546313986289711935037634180396299809255963615100625307105164202745355779148553973270804969525372893392535275494681945209361557784911021807242548482249933277934941277110123536198190701665422474124696781588477215114224305066488697991845602301566129822661139014770524916098168986454490922745029330570145783368090216704524509386285880419087430626042500566162671525854365479879805060319301706308648871695250482595253579476019479728613716739724162114524115092072069016093199695934790872110166985190929762920337689941636015786350831688037551101410607257418852061417799487512281152136847887314728865543486299191515541315692094487710635217820806407015329548325171047581729564641767632543922005783499910318492236959318073465777787627524801856489268838618905637545571163062075845381921058070452528548561714361862798428843528270576780583842254985635063383722578808381336303952371257706334998560489180683589417644028595152536136480547287994822896035117928218597045714258106307226833225836584427459546227842059067265805425351965410999898399960758724193503028168527312744609439365246881952871105639801246351950690492103313953475752104070281364637950062680699124935729061026839227474709013266295004042112277819914278161218335256161077567436254659685069632392473403965613625466297808319954226065521203892027659826771196674675771633381953430495964631033350944590220705865514363820607999057114549697479198392426980037319910948980478574644525124316265225382905163320470535564525280701349350575861978692102534369613985962500746172954020881013058535128431996144570875885685829468205105956172852418397285069765854004360259551326764911312445684372840789770398797060129311598534817972681186151563026753969609694405012615182270640644231760726003013713414713094774111125113122270093725162504711744649659134465073298625449591197451025174964547910237861469145968584766161569412371198774368316)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [38944762012252443265240331392658437,30506001942105612037758934926011398,67492380610017845541107868600570903947070802200939130363035155405416429319429223297574947908253237827930173844520,40989989317536297310317113549445701832254852772560247768149875582097697289984872855013178167534948148918122170149576141548760,612000591288580769205235628324170072853534376630453080890431320175957323083839038542974283135854846526093539470847237,9119519460973605978293753684364025425070204663746331589484041621175719465340062488662700022895250232712473870,11196324492943731198000506512623504509423922471,142244109452965616149556444025493105961,39668119465881870796811944221132622879482492669301336277024715196718719045323013104951535165533454803660032496128154499394860,72151925796942049122610275877208732622749120860761684167274367132688342576315052431538473324376448896021953621332,72151925796941501508868739591042844526726462756532758964536488783061041311045734639134693875574306553770914459033,3044563282900925002415771611818317876764675259972199694514077087734857684375963478686730021507100600563045782590095785420040595156434,829419474954409802416448413734490844494884033455875334750359268824,38483182627595730816420970709268245036610005426600961505907358841953809798761501278967793936396347854660881722854,261908058966828556107398505847447068364922776022334617646657046551277052398158850047881733318221223371721254646647482393297251507972104575896946001824749680297845195665667856117247]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 122176429736704961699331505315076880998671108175936113913010561209661529987191901706938205422104602671449583705662194436937636957568686926330103784063385532300708322632570938250344096884361653261781320534969581268778864766230282429131498543282514150945043425640608108803499126232251652729826912325659562490872257400170396315815962765593473265639766718281885875828944250790859218430982647527591544304630355157525534911098070449366635554644364202182887158075248617494138650856427005648035604302722080259336526246434988807839315852141062283731570241147278824699869096388238852729310485826844734263867752998807360777620071278356120461743637856316077959334369733527452827333952331587910524661233482954966633284248215781610040339807893199834466464541624047572318586152807095970310477728566227376099128369534524003331454019538990683699113909758331576330904658547900941869393736805984141647414247889867609203572733044403826943473138955304704472957882345496622972105455876769917065163538702778995839274562138431538952704585419325876942957636711400661568200436572803605589678539379845607575201822890246566218087928149371255036964591077793723326502528869843520406430784609131655790307779292490688011475343717489057563207160471985104014338057716134835275412596867372819506555548923175978998950729456214061654551874017619582121693610289920444957105829245679009565345401243647026400714621483950079895449798836218007038893698546182372617165031214583232841066086754938602106910394537104020185306212172297251738866801508891160110826956006122878895536942911102754224989932915793057236909528082367302146633965746933174007178774422536462519440913994451893337737036088994561713099385111119738045138422470204566685019301669389616046139132084579224333681415811006416189903965687950772889309200704578140208845687282983921014604840259954051490013916810871946046040306572683687073079569192552439478098979086324563547660313278005715963313458305082836113391908070528131050471395709139909533388187231987996583165092792553140195227757880707922543511200764840130459125386752110235544057990406836374539667998408355874392137481783236159217782694720979553277861196886316777575466516820226358259573132513827566473414706772916294249787597836998427479721728104075412943251560876660401111953968959191823117563488187520997483312776453597350133879064452741226998782582089544648156130563343672492791462214656540078843610258620395607793406822436055591042363947778399304110580349710590464161749250395098704168084923399024080210393184720871075041688187480072642942691953114358457350110181232941763870604410454333153039395941101862216433421734368525592218282690939331462547341525587381509905023689020721261314085866327019736070305191943496650773798248286910263876587663867146909984221677849038088225379368713449444182401497398203958231812871778614409860152550783451257)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [16714488300617575247801397398777390,245248975186794555795613252261117013551,22717804196366732980586532435439154,4660951425692861371977570978788890570661653347505496846791879947777001158913051354555090101010380996726599223,904032306555553959090758058844574930838964656335498808,44542449573744375997458735486316089,9101175952356189843933504302383244196067922440540428978893946093676016427107626724076312307092060930230562362,4697654129344914986046897244436526075370788561427256744519714878190529654191620685918212251417136838180187708,38483182627593543565696182226666877456666898414108829908359384272836198387776540857767266803623114023164660788797,38483182627593543565696197146485386556030271142508740682161057218185872779206960329924200546369543147339366116927,8825956118437381225871071483008714303809616989032610614819063108218470844577917229514561822406249268820160066,9339699808419157244471895363556381778548047546606305586536283008241141568821737826522245978302917422608395844,20122190605559227364356644617629261,38483182627593543565696187697343879948696647813773011675479014197466802367484154220897632731529811412781365309007,4697654129344914986046897912273421940232286109034938473347675193133536252476430580770326774300032878197714513,30506001937268728167673103746117202,22717804193944601282339434295209556,315254232085235109619492806906029271914797985138988720362380681290639351377546134439440110752139833724614055523626582,2047280961558776777804144056641924014845527,4697654129344748103902620199720782758485029399254229087961096610236174522840760847307571005621043533447278170,30506001942105612037725949577178715,2582562669242337762428380525499527082154220047982983635662725962903825756316595476255521465183347021221265331135386332768,9266307852707474956100349094906714996442557466952920590576680165380760036786906312664005384603393400638647906,38483182629838483195227502801459561883935473866139830013174327078730500511986846668257976742815538551817192451684,38483182627597918067145748250212058211009681104476560405379079691170827466978742210301149332954063886808002965095,38483182627596004222761563115081789110978694549908345115426098576050257817805960683561347369755992923983482826345,10889951637046622171494665050459624693922386250366713526919996992088109103448948107736301182381716522295172099817960288852794403927512839328951807594,18824324433768419273541641257102955,20991079307321330952694495772689380138411288960095259565706294615354840540532595127726012714703257932435917979158073281982060,17201266174630529484893905223954031,3061330624213527455532315027827223861889989381065657235706516963972625646092250512439362892795307291214368091726981460957631751499382,69453588510943374530801926088682907204552838205101696049097337852059444801013276540958402229336911480,1408686130622429224569251328707637415429607985277734204187289854864124649168237995364460678455769269533634670229134867853788265426578,51971345130623693421481305583996923398345163432606682251634376875842971718538303700581445852608909782508465541261842351976161497686908590892954270412559,5821777517615860332035531667902275036588687612258282856204034023168008260021170442427513082566817468589160086942634875521155619277899823404271279771725986901784,186371999591518832515422262820937446582728992919134522764541197507728844631842,186371999591518832515422262820937446582724340621149275560019069885335317098276,2484484004688429609937211410179791293643869989240680825705796286480024035656332042164248582638122290887871703025962393603400506912712,77468195895319339406910677197494039834160707940298,124841003869176549803927886754707390996404930449341480283720701857359895759461021210750938,10589745516807471870497435597186427702630472697816158202106148434358605269236832501374502760321098564572413751439314492789370597112549113041952813029,26218955058968944776983332775091425749932645401218312485026451690398917592616105992449200739813716392700350714969471062402008399645256008582152883352934741394256113370736472062,25440764036477607316695006816830725411070551854179319715475564815162259411410608041007428081458952065463922064861219102224150726787051519]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 25219378373054684887190018031306220882726644252469324448982257774160187396935054078179322485373849457529317244637593945400855033622527694672038449126075743620570996666989769599676249427403358551169898774603595027674919177679172701447016711346470208564067415354744005247871718612114379418292707385872939322570750158480294543428796070357410451617753127809377383195906933992376234591908451688236904918922503456752360565078121170601280124189931247365556161995682628388425052768536828245191328064902182474144605590114122888586309661155040308549497954381308492401881082216341147422597577212818840372810834049763495748735834122481125041103829493472741507197862918256694426330921351898297936188365077109650226225032697398376554684273792706968444529257846500763170539073805314713045417301876580870436576412108364531532730239903341293354894342123157803982824177900052066773069916358314175739128346707329459018827171589393081738021314243043764039407966700403896222882878970409644174710831144187564757640209314005114766254823163053749525380849790433187949490143045105997219909493735110801093002570269998227404827068763696173052152436651134579332988874247537335340471471244607975944515550872798925792352010749073790153450429607989620220825997066744082260654819580330084763282711483039804706672448825551942110574462322330477898006987911813413625126320743553532746265569907522148592367433966611484729896775522690612018446278565396878835006998950938690941542913595718348013529594400684709776406531753219894057328654725079031812281776100878209260525475585325765674435699996874250435534741786397841861162600619589862751592727101252080783568180155186298028991470279760998008373625276026035432233620798329005268692802531362286061398017279118174942555892092383492109023445263791094492061247082517507135620409246454538237713168980583475945748142837385786257694826104446412174600907143993062539054476979362592727322574169227114351650607711753631954738476208799426104554818112679860310452356835916799580718099059946434200521808347075135117132551193518239067031313164571901161232676813867401690171539424046328605721606602140622964471823930687985430309075716402769749784688384253344406450683046257904515832404674589491548019840135661155398507767410807042889395108390481194972013013536336077410841354373318119343564073696252402338882865118329050846132800597537332862425733084819945468773504413029459621102508047903412830577500153338443316167604654662963035396565764087684957038957495788720772812798934412458657577598799603448500941899795116741502325385583805898326479239555472733272671298967813292337926155208678928459601739798341584932456475898959825172378521958444898917053856966812061144771201497594599162029687466732221044751928140903513340160745821043386303543150945706620020545873962538424699509128496046201279987207457807325444248375796625493433998753588627737002454299347202729209595130192105155687659669030576669055923789104457)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3727409331793117627369760050234679616338420081320647733296,170161630427238465275282802892169031868,35038528731028451527803516647825248339622330584718309510128916223466023000447427749923624098621200488010507278722179744772290,34482631907912294306931308916125893,52380593884673083876382430459429321200169079289157371939250010112898982270195009788443363822462444066363173416807122611220568625992387333797530877145312,20771485322891970322282336332034274,6394115464437632309128714655702150113082137154327699693427907708973011643599826942926081852003180917870298332267839978171132548203700998475650019566,35038528731028451527803520202307941198392720054347356864851401625239412123928119762877157086119048768390394472696756612215024,171958839053580244383765456156189446730221360974785262064182406996511165792281716744321543294327245857079071506819449490472284436,15239647161807936674197124363935193363238459462861820181999085188063188488661281911083,4519250077807427460237441447227136670983275209347552998586592917214980276334111252604433493221639910348355684228036407625,2484484004688480046969722518468814107854821715087980719706044366566981333477250118235575785561633981919398798992816749560040087728478,303281738853568067619288502219212604151101855710661321573379537990049158261941538593183559946188425733309782965437404731469312399,166730899180826077914289591586466910288196369578373109585683816626323977949943120555496088460950560798854849246020909862065437594585827226035,15831063098484272272630839759532299889696388107534842362817743740123805118171735159878102116445559653343422751993956567442839351561853777840644517419101927581143331345935741407,235901223100487474689347144357224606472599120303099835715401326021487778059616907531916653422448220711066809193690591626604229382390756312743911641672414987762935116287]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 257315140411269378473106531159328437772493259818525587592435331616678063295923399751437355682345589111328934648513462473476590784309583174329861980389761625387415680774712896408132927641206238774817504530791086656825455137689357676114313805087228418013574756156299222769566863609554781436626787473157176970925302069563766380493084712642583788911081825350354369469951020640961546470893099555551761985152184335312072523835821781144695978935560044007225121253036427792977727591059669265003365124474346676998201098903119431465052648511111862292884806996666001184720124627884378309405845501172757140517161943483969552236809630005020833249770144336480646658580236129313755464480447600132618599265688475061800416421364064745495631861309565869368999205082190908362542870813919323659597056723088039559640856628862268500712342086745656825960313435347854866804608794360566866540659286873955428698353496369875203411371348051220004800862358583061336920143309871678083739018533559415467317831376444972623449342389088462460723392099273249810708060672538670887088052407519513419508601186656980645778491803778085982156374110694677516947747956693027158924338060925682752613436846184930265084841733293393417480070051698630233816300401859563348409594584582425011066147455169226519022259205760959237971697933190629090856772734429455595817962672200037273999451551347242095987129465755670403106648123148773520554484298750403512545092818843959462845061864044593664619436486055542214348185434609851318068738811826740165357746740368775345833773530638907003358228066585097939629463675215104852696939731205066428421797091595711756459420662312883003215397981202008909004742144564093827554657310748322593276636741729923620291447064873315946826062497706910584540091868010023718735261966121346638830573272756312470769323636591315711671661193095138173806700386856704394365878983294862756198910060735510673239460543407656792042837000636053876310262432447715228016417335070002083171400086024219006601269367597246695517386714108793669214010135740169048293277583448134382992326369963435459981625335245795786070312513522394504235708403056359841702155453502690694807865799042582517052456150144321469221980535188337712450059445607994689765640210369119346376468667957351118518916579264952683234938543284154412343654224328910493342047983899806262562613836716497194397818991201218136220533831008704810928248853437321611496946967625982300620935035918275721639939120017916205894547006701711348200959874796992536586924788411285719293701143534933289595261259032362204579774019895038855463445199915313014063746862831267632682535585858467598660888293479468806487708054225637325206533015243752974331855488255423410323459124812927839003761540982470428063391382261765651511133585453989631184374498872911614223374154466351344)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [20352892966408028544775966871296525171546699490000738055831915450916711083845632968582843679967651890707233814811751864771593052478353943,91661331136556409992678440225745836321777763563762107929008050978173126686628579864938881575323095658404314741556800659898769519439617440811292871995938,7798468738473829188669423721994902412910009474660075124720661877547512087325418194484410999328734175438156376,52380593884676061234945345408305362746705926948513559717170120524488096275949884202318469374673227038732943816957652403046120928668279937856868221825646,13787007458465930168044300571046828320138510598950916242186960802954146410440368544194879617890320257572249420803935394454366045177780568619695059592,551666269263601984892265801663468831907138087078558715647777455690771836801042441705792369822999182225579666437157522,312791155337428338215864551471073853521897586323740886393034540481869816130634401591930264361351063766754831074702038,446104105512724192085258988,538826795806684695159419281214296587842907307040158565,90620818356449661624485826252884124932974590571373,4519250077807519204670319904501782008890560353147760382130126220966476835883088515618495039957336337465029453148850336638,63583038158396060446084559595804236896176435671942,29938936274847931125869372601316233,2052724147767557444167490197129870675391383,1104551792654231762367536191689183026677373261674820507,36160348398496631309207887139148018404634049017135338051122115,4519250077807427460242636534857936760562758392414173828568569594927026792320342959540451584580992660085911852665511457732,84415795537813859911224267838415483846,36562082936502700908308256603554169742830581762766727268119515,84416120135606561184357711079696544732,774433391252502041140610390314745620821011429074848740890886165670549603190497109976654534284397349697952953178792611541773760275238999356978163,9048284725645687470989769033598465631880918325055390331896,505897127290185061446911175791347907172519859485759845023233156549820277350571983239082620590325115435702213334360715356807054844206310604878001121005284156116763259903]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 454742841541350334120254657732051516452083211132333568597675493652193625413330624208859806613786149445941346797722703693486846592552264805279916203068432937212167504874305469631922623855107859823832667639145478230778991338967101639654244666860815095069081668704772383756523537853035528307411325069533076609769122274311717940675872377291779840777219656402220374831337506377704394842731589325737977835125259869848729794717948224854710246731218720695150237857229557767327446643373933487212590154778281539502986772419055096194619921439895746621649769589697399846702934383478377751126063100815593702297852796906680403784006575335831910622053082539117673417057226562123992217673297206056357883292295029093857583122335809572572374666124680490130971203613917940527919795847274821575588305257015761106941468176821865113677003891944043026178710983710641161047948985538528043784779437043846831327666445679480850667885338669370477799008921082456123563521101162653719235203172933688759277685590820496400853425401040754457901852315238605349423805998350673276319107873557511171756354563195060529218573080615405238133883809300289922087705177083888540987711000153960252267727040148178292974667637207064719618349810079505834978938396653969015300272761237326900740548584128484085742326810999328813012368086657956799743188999971652159395818020873224475422835773280788935805045083916638177663990492003155437034815941708466589720958006605867168590662489281967955131475154034201908764714190729739805180475324277588844295067274057430231198512394203398174793717899122235905499058477205486421480642635599985285416052487447085466877650538787417669182874931231217337259289720597783467087922469194388786724517913162071718828601807749118131091378698967369520271836894145064562243003546134990113586961053397666345899168442688003781835602894192583724355620569764233488433786679597267771842891483441711877981042086796123215288177546439008511586993951299575282121426527629341698318059068372456509226423149056051870004573857502107620931507248361195398907604440926032973090677319198624118725812236587010626377217190114880134801335317696483302342563674407594487178266526381545162881121220452195251052198545855696315452149011719205231665005301204460565324524016315571398453739325212261302462181727977902941293410150355048228871653107692300416523327482046227116491524776621380295452084362397492434036521685551875941367994418141110154651833942843151004637231501340676565806985587604449158136242672125570158637793055540731656614379789510769344169123462358784397090164804742102569349523863320072812110904158318377490732943292181569610107630808886308999588342586733591228557959874171443862557626731607459107803866008730689135560305997164075211498241904931101621351540437950934426223829400276374813277376920890153362561470852170588672842555956525826740569943253220136315907067885368902100)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4660951425692861453464481134174123052885396226628823926392942736718134238439614669612471138096714149265519697,754350424071094147654556793114709558174689777284297837,156516148999478686724706339857060106934709132905737109728207204848851363148954,551666269263601984892265801663468831907138087078558715647777455714717079627071955117641542122222763219622465221276827,30506001937269170889537469308253355,312791155337428339582896225941952637616373148977276219646037218647027315186367330383804548774214667124066587538207933,38182514108393149888271249176977887746864605130708865023143704699615495130363680136103558758743476594915112236437,5909976343366920784433604639620148770082661948947191084443,120974352219143707450954835989004858828,551666269263601984892265801663468831907138087078558715647777455738662322453101468529490714421446344213665264005395920,38182514108393149888271249176552899276678376566166942082880708158484487570008508783610892088064815706936854033880,20352892966408772232740855900970346076268236357420545011100250267288406313740316675097984530231705228568978494507205404885121203756447226,62091161694401221242208452884162244427181416470967810184194402472424408105463812856127210323073262218988563894066144737132060897770522978078308319624113806165259775]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 583053292055955717719006099127398884637904894880921103024482978560429430823033968550088851225465294171043029761909093668015249556471928484873472628270677490418767440596365841205676812171509663599865202799140248359860942399119742382576720481851282965233947636284046559453227009971694212881359883610287237153553903045282811678197391790534435881452678781807595470948078161939616230067267460379641169693599448069184239773773416336489567584597390311573042216522429079939372228543845594716918380983952504246887389461029132229849806009738224838387639838215804721922241233743338050086126632297823100752597163992214249829216902184213581849042910018047437280532066428837222842807018507772077006682443958649634168712065856599379868593227013267426018401736433195398781747354003213052247227196865480326291988772029711443891733341011808214698353075903930660071845901557193711748238385172712095096065354232350952617387453299713998642485902594820972234680494897980091244750248388744148514917008763884302188323574049325841454115084014880199185058817534265071934624636616138224754789265263797011321771410491719808568135762479706561491408559919903949573964386101641693602071832903876360525516948980323004864469831063735215686605992929791702249456923693958034992077343628604641580453661782576959838279690330529024842129900294993570539455540919012847397321583775404496815339805426471005684537729054715403676097123597836382938020180305844647193965385235652609494600826171554192679701962392816724995902456288615716296499936047309926153708249037628456907175155511788938961304754793103936731850937489239554587280074708089506966846078876878718009266126307361517061270687052621047948485187577121362241249149249062677950364850247214673451305756835450318125741940027107203259884700734965634263835796464080318904068661109144153951356176377545136550991144668878516771245183519400273715526313003767826020257140500107357360673748099854821955903378790305051409160292295313787328246438489865700937974015399491630686496522627051037873349791523990544585904548518162001154020570313414085674105418603264299684851561723789786874793427777854678386333948109627677121243911035855199381354018619054948017468832753744761764628990081454112304765282974727509680038136723697909617146117947103782573995562845750318568617310478815745682479010587902528819934519221283623851342298521447569138026079802976772505166264829641698896015447475051887163617291504008852524536487564660748454567334966116307964740642060187667147283323180691528116637518745752326010299879475226065396974302548309769458869512135763859808559629163332199987995008950955513839969804270460731631048426324657826580816980731485241175350613456557397323620335775384150251913327969377726309555418983846673635565781770145161501459868135842408649529751028277719211183184)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [9101175952356189876530555832862699704597215414171362606553083750792496982918224424724122288596833024025409258,4660951425692861371977570978788895998747228032527135803387208663537947056300345704649153268592534892302153468,592299588153633791580762976526392868957123838706589750558988212700894045575287163932893223026746551239594919847900925,30506001937267399659799836700096256,244591987909763624186083913830461126401,1077386674576104028871534508600784606962403549872965393454135028186904156359427799203791579392768269727491,3733778292070642788665792182025,37930559479656249833231,297767274564311812705121484557294515984,8825951638126876824805082418542136775263139075687828757979886627688191615350034385265011953067906290627491602,37930559479656249571092,38182514079275921026736210681089166081569582893083666567608941531112897193357904134564782496695345947142764214039,2582562669242649709598496545016864078690083841154303138142698362742684153531667883845708419074852220076876804218157119256,250576191624432616827338372686675490605,4753999269073784573876480522037,16513752842331664752073115904214629803601804569154937611010708323963620681076757870413,38944762041267400769710189517485928,30923207357070659043483536156018755355686932214686999026407796345051133815,67342073884717039171496578080325376399795918547170549763311494328052581064920281504814040742948826577395765065699,23853123972660556010098743354439652,10985601567406745874818397235902438355040311923445037053931,312791155337428345051390193267338542605641647813049626464610505279707612052912155010237807380854251443558503046821876,324943220849003399101521164816591720167043327377873063766987841947618532611737782496937913933791360024959380938402081521287673855]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 25614147434549983297427652966799708034734397026087768315339670105303212315442972129733676991218463180510457967038540101653643141801764131180714913268036056594262644679070543782520417622407845788430880135095285347084647499001589468168470886404923893088208914153191329933783328773409336217325623210719901835931900973426297514944595954785660790534604428572204334144479599916333293004817806851695569133156268008425218505916356847989793342981736801538155469119924070985660484397615756235273934463752033710403430930795442819417383914417056193482528243922653666969453614065173957383593321988127815703393527741246496777387360073895244149303674403497766518288607207268721394905134853887580151757778487861834993239178037821274179081536620112451649463525717090311893887633882709256643775445353141433462303520691773912622670034780278927495107354622316354252255396853960138902590303640572231943745040592186296663838162177069638262504567941810186714092467202465890713164734767067951814337327309034673900442169496410443168154695706698614977880794998169119234354186665090527872223144236646794787706383783829794278041639926087475267327627946941419845405406215498321795823749426905869498917461576066496749052486149582454416451953216058509374742912325088922563101187104134104508995481592027407739734812094971600125560940126765120223384012502790545142445532403231890608549779787553751665828955258753689875243511731916600235274164749408303346819610351059304925384567905277411089469532177714641792155290020035093363106720264352949994754918324990631209477271983416465016420161521887206050191806619801702207284774917422960821039780712865979911667951306585864422201825303662453040376059087416053240446284864781129040688088227010882888827550550282303953598573050457123408869211777988951799221058670088142537533380610986703182304096712715396178315035124011497575069763900450010810683653273028253614147320690399652899355626526052223333397125781305675090599938275625263331679128036742973858828087482327343049360705590977261641268614760459540677515524051329271500487168836536152663255134583650496326128693345180063774992432649716189515930834289072691020932658668163055104264487898719147854392060922276779389135247922748687400200396248185414094886029103419908673389619974879904862268485074521901242243351246211408814472815418769381607066830578474485096829943716621778049353447711105235065705315244038079904239333475922542723884145944476296677204971298516041314372273898110300147315889688736115099278326156231718798035796717600647876881669644490882768151941579371541028414750414668342008964732513034550278066022145350396881291563558179753760504242083772476874375096154021635534499986780695183035177606845959119006401071400382363168216531121217594453263170775752960029962610681205179769841993796480377244037797558091247982127706510543827618884353504099244867486966719415555330693091188978499093626747513856)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [227315350279694818322863526147483547725,72151889094243864628509955381298394622375891509582506739750501189892486306940592488954854907457687645729927051511,67342073884717039171419165242122660139486231695646852829766280520991237995039092009365612882307593525337650215255,3248480404210434936088977520985,39667877377492723364575161391907460924838900412123453728282803289458393614548359640148920986055803564949630734620512374339944,2662066188094835833262896923627568495756936891466449219593703049058796261137528292917789364427838823156121741475647616499946084219378,39665940690084158183132919452995750648811038909731614988195532320943583344962602631841494183805932857099599115419865248283125,2662066188260130115753023385308383618435765585829403236255982534871765597468069192597746427816200454176814815413016104628535479613951]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 25596134526330616777011029211368126355650390054890862894525239002897229025910422373517728120832603105710915575164531773662503070550719278952656438126658207937407243940895481338382955015109910052050902623729515734701699106305284071296409302590725485041326308998033106254739573861960966753056061244852329878327172270060651481104459483073497950349779107886102853485234174966476922169314502584600881611783592981734155305036048014958978615313965238109451345036434993564323764511497394535750793349907049267423010988229518324448275823418269604110478469818682110124958953371892726402688100200209380136271018387781546169708666442042536352633388313053954619283727678512370444853401508728663501453964943032059999544163596276059979459632656285591586588427513575135701394799869606257156173510823325815264120018864035191387304576882862412377940916145824225249335656152602100491104982012554287159536864822798017534605798475993952789322310757397532946635232693647965219288021209073866897615240660955610019757852999734576002539787912692749485937453948741584153653609002179234560532436787051640108088968440470096701681103613249775783236124975952062378961497499195824113616705538905260876621496110575573514428697992387255215866041546664424457562436339467961541154815600192845222290509824758874764908197174402866518329926426363278360356195808108935658928541977336903386503047990402418654319398685852660420924171030900720390302653776751742443328816577220064224469450514200986959110483263078998633335717892287775417993531693425608558889897892560452283554764498163430878526518512360287133004912174940425416372127256516876122273719546096622408512148620971907393803589286056754887047662056172121043086251008313563649614032321388605007373814419594941253864288817869287117614683582669837723559765354989936725675385758468576426413525809835600785121405857458789302210728370733621140932029952395579363212980013379419304502635253658497753599477129858299447215228647325382590807613023191994843741833855265629411662042148133880827745590039413768736249185651565096526708694252586382122746469630212103844310657789428598119235900785414634375933990500796368393421185614115328331966340449625699111691920151934538064491113380203478957789032540949848173599292598545638680960034190982203703961802608998131354623344307241821964065931315136786380674129731398946346554250300705268124217261318835333437491563455384907658028879743074618731142294092214751514941418173634466425455750580542572286030071889270304000878400138065737469432462148622971350621549333067950977098746906494703741804850624500355306782644871845305607087594060946382821556151458147984708953336744193921964555009206336849287927066904101339982358560766386745629078873778616421663018493572249233454691956976799193662557776889437966763521269059314421516425233242488577990600)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [30506001937269170889504483959421560,568963797081648116696480832371690743488971355896667095555649407687622211781358526091911985510593270495912,29856964834787577992538917440109230,22068687843956943137421666868935345,343615741612568160409747186292697938610,350926495292236060458169623517155637940,206045106079863440555609041424758815414,69453588510943374530898273249001529268700631067623733841753781414790746891553432975517767413587360440,250569781907624042811965614090527259321,568963797081648111225803815058273571712834159912461384518966598489356561216245872680296413651297282144955,348932653486757012514218377358037039807,19472896063534011311538107340733120,679722789401884042333007096747591865614323127235369815244278440433223206469531769661288796551005487266000035339418305,297767842154860811782640174700135725762,122767925149700321522612780850405677416901294145297578119590506385605111431728748907222404575199869644,835967140690066842693339587155652469989094301820772304196784437965,353584464723875827563219733036420643535,330047521977629370054982352,45516044848801503605796160755841746,69453588510943373620175882857872405211056073717854870062945375444515958725187270886240446149694700243,9101175952356189843933504302383234244191348191811042703189245442858420654581610507740082910826001235991182037,2009142084206316353665429595411869469883094,1110982845708758872300775971899641613901758440025795791569576372937764837602244281370098949467391689603799,29856964834787577992552119096752858,60127351070439651250991016294667315859174659462166702593627096557624492480613980215141564647083787309999632530139,8807603649746569994238534884687892259771590995194407463166802445165299867250214105800092528904190551514004188,2069001871613459173593639282677774916893406,8807603649746569994238534884680481566060402758687298920126246419062690588231613109701567243527684111217048287,4660953671999589486252703663064027412290984825917251506071801146787844509101930548732353279488121341969808097,23773307682602680281098817367513705334549101282,84415795537784845691319311970782198499,46359112196560707214494523513956746411274277677656531112177036846438889316395026297671853160594424527089479623801776847829733,12163225700840544483585937144381714395999400986173880154854,131516928048832369220102789758876162878313971868870427865293588811244923428526252600116457283292084967,69453588510943373620175882857872486095834195779782131180731086013172372314171268307852411843406576360,2060145019929749903983484877545,135618023157811458661170221112689186017695861085344382359874465720309647601484028231385447433062431466,38944762031595994212804151236115180,2535573241235889011043306945267,980554908393378670689491466998,40242806535669791468540917581396729,1377625206665916067359056995667181249968890,84326733847823452378925829454612936327386385740606173887416008787446014254105271153776405049180829985158211943164,1257866775377427699580484565759,38944762046103104174287089580915456,297767842471780715837319056215852989186,1005714842826402074404576184712924732830041101655767263429276885192466619656776716937197707283626155162372,72151889094237849622226466506451344194393477454572193898862566948539034181821452478720981921023810152316037872397,69453655358316969601916759496229308037821904660616691346798966538431182814590313745645400060739042063,9339695328108652843390488064496687014892458084790565061361712737761623529028132234347534431211644536385288977,186104251986525289929022521747618118418,60127351070435823495297863073367039643293836045482134357686905416027210041343418901521705780200568502144104250132,11196291815866810011968004041531986138970045205,4912451969686253803995791801110,40242836260739172444785331632651032,289791906777763158809924318839562713882,38944732330706457938608985564265246,4753999269073784576075235343139,3039185820246116904380898296848483151783308798540397877651080091878560353152516255162500097122793160178736272583428612045074807765797,98212308427494490739309628325707482137128364702012225262919276172326443878583163100056157848265051368919364446358194238957276758194652227684797740333876,32373003811553373743090384714709865,27423036036831769076487460338383750,69453588563907305594095758672761620384790677810555419725077107588083794915514431210329416608665156488,26611719848063515574542745813040010,8422295881712624238765556101901420354994515053783614516828330020891821752960827195725253047541331759313566603,27586176753566502289896292148362126,2562386379444304769987692121021968246495311431260433713191727032861505346428454727818202891759395347020219630431145933723,244591987919674398055284643812219468700,568964071288992017101561562890119895760188253866983484593154541219545247921572239006448266011526954073015,3712296990905268525969966705976195459890969480715945861966914385415094932021225902659951453829492407620065674434135047098,2700641055006952283004910642276899954899899,11539956788151975865439615478289583852442035311143104173801832763165044042659312017600089941382610789137670325406868994050303331166960574,244591987919674398055266631612733242304,26611551471292030678585439728974785,353584464723875827563219691251489127364,206045106079863439670147307086117813189,60127351070435823495342680848967971655474232910764152536811780328450270022153976915095967201331233662935960239051,70273907758994043169751008187293721291027930468080237118736919289996191090140508893111140907753782222,568964071288992017101561562890119895760211291734328566387086890750546461140142310326113721095958227434454,4660953671999422604098976930503107911900357236743504100042856768194894208190873593002868758215718648334629848,4660953671999422604096987516073963137774154347467032610994570233339746192366347237066953749585368237798964223]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 890705307536306787568284274714403487471883849411120633843865618590666658315122401147450045289352492437300147492984525255550032615775036528769673998231425528611897009653183957156242809168733512416766723939284501300142381892389187201911412488822541513113977699914625833459749707218874256662608874241867919972216537823286263144841805465713069235319342401632677728913345125922968721049831219012014688721290073525857597045390266800938014018931537780913016020666477196838178638399950828195696254887915179867241298096607337570809141177117185701316951055372914312522078852401022566335005585309283109250860333368708524594431639336303642483456481231280092593277724227012243984479337917422772127857795645183773454260069010185408905184224461458173468074099893603881684251749571453519079734263506529547424547588100006665389923874370035764662824046524434688328334255010038011482563890530742842142105659870118733672074573100707826875958744086625229955908532918881306432802082407498105630690330095544405152635096596300393358555534097296894043161029288609984619453489500346151162186567816120008122881341658282783506455099145303437460556487770816820329178509331673289333814534526612166002060342045760168347035536148152070563328758594812104979822664074107811189126846270169849315582947838172426200349389952683761513705326123140991293242293650364198132966076081801119080726315844224482849057425653613307425860014029820084100673477627397671272847646095293972152538748721757615669095850272595147642843860581759817935832552385463491093750565873916469862956483207590156797606496779463919266565616472263437557257460663691569312831060699478708673426843323304106006962686426230191727062542695622965798929868063277578946727273103271254769615890770541498309965573422776592919321492510726626646426359454935208451625186628407507383668713933714513029630724054129904848262904403704292791286625581029970527988116393775918864450964228376428434356839345878499440384552050026515427925554575773574131262471433177033921266946344527318293129516930083639482982612475462570559182884676937973141718069882335864274913645860319131561030087901694204881993374206261626753708154525537645193067642335566988726725471693094895273095907999424170240271562689896900849049417228338475879077958086989871671687252181435409865764348717848033109996150227743618375536363658911518135715728682943682797585441493469595986041662024763957333913566323318389224490941437756938350304108859944686938461074851619357200242245513318373556555553725832787236746914354208512455886410069215711549819601214108445759225831317547528346639174313501140374777516786908187250446244983150294462110322621577983002100949694292141771628255525570980969138827642082436585545635828115241554794091687964162289396890050355011151637407158915815141494273106092069824357513240533220718470262935171982617267253388635669739170815661503238614954047260626698565526430129488150175128047558737260310212296458079705935270326907795828796597226440522476104818658904995636859505747903192290854962649195506182437522928265428352423521265009804090387288601535973554986908023613539359722510489743676324799119893439311404694401941486952747942121618271826695728812993814661288271425872763480020)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [25151990551133740730670292272987427,29856964820278696837386727805336869,8478225339785099284374141140134929057362500635787598559038559076450990860557359555780095888178473,4660951428153585317339053552922527852631952103155541913785369668969410768705089004553768214370647537229085994,27748455844689161159221699807067438,898207095201810431806486671259237984049434519526495780287199473325580208370061956088779619247101476715826,72151925796942049122553237874617565602905237416661681142780435897857026654755351238120208930287191849904059301172,297766625527204495851613866249605365045,204715715834672573900997509266607881526,3723877190198438901274415643959,3248500954916242623680628407609,30506011840787566422932642013625659,8807603649199423508030416670219961943255964324828075052599115380146675124523861899222682490071969100772523324,575683852328263663490809430836935477989024502223437588826175473953510960372375621150676440879691175411005,353595011656118440685056017081438387518,25487001078328769431269083096751658573132658465663452047357118794357303118514389979206596467925436797039018731789065091180276806083263810,32359594575104810892237610817837604829026347796100426760298556798824499276823333551431,265859879706664532434231938141869587785,3308045391662868241930391076170,69453588510943373620227765855923897856160210985855910196509919934988740328175214198147345081864142155,186104251956814728986173395150039137612,9321347339181466525010730543192648804495777330277509139467598283866006007755250296762556952965385215723814221,40242806535669791144319127806852430,69453588510943375320240903202505352586859984489408298135078526802057245329875679568724749203548519761,69453588567986350900782776674586156084784744894827085940216903662977835667418204126624958136730107218,40242836246231324793729620228193732,69453588510943372952316751291828522653028224527983625670506506857743057808536799432667541826376416709,32373003811553373743090387130629583,1034939616672985752487077775895377082197570878391996107552274281695834374394823373790705204688,297767842471780715394615212848554458577,171958921685603432344933943692557674225609775731314903296377675616320484980296054427542762867085948209240423595046592942323121663]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1701405294486099297106098933719925847043407400773577610065776875081224684871938000512085191146089075314407628653676401050682217785761344829527328683848358409761815142891962681928999190298631174783011096107139997965182760530494034965375091299777413787305689186975178609835363359705346268615599160669203576697203033981609102033737250938163065221796053424152696124390239537401602557622380960519124315635629564129029056725546334752151632720164406164212512386657140666452013084992332394771903782945271769592902311464954737705510507533233651683834008488970835661244166117913090966053883295227614741003994972544391290236502463999833509790659666576399075393545209128367925553698398572367205226251528516868115592880500476628404414618222838367021626319819060662828971449877375433978669844634042211478567773652292767956920926113360707566211184644354752910692923220063417582130278472001065568224890038206581036756570034932102156982265145021543107845254000328817809096280282307245760276214575566276969196718036365547236918333701420812474435793884829805054374044098920092416206227355240133220075529516208077303331873566537075781159764929075887579995484843700971524226327368683990583402984490592430427269799854620675861967313052339676555113446912206967861020543125297456195322278843119214825030688237509551830443041849716537421040821795257494267214603483992222294136729384972056515633733579409409073073722707394991804585074142898414655267416150118608415080263731026669232027366428252706181332010141284967904115754454370744251366637959699595672484604869192244844297831023641721314819957621002001577789435440133664753432069715502932465274221939987282794675992280846883297174067331884287987686904431151992353822072982548280771586249056251671560756419721304768148526513335932414134032582144137242940850800098246355371227471327559441810630276298443108805431824768453470134960779931315175926487381064617654360435244069140830017991794023109982361114619888479032625229648231133150574833189680090675103167296488833396151868845236338725050861688365366086739111595837094042011002795011664687549254957259940349077064553016804524737532589642916260309160617321663697000766662518531279733088674814267776949438089085567533670210066687534626459957368699014661390083166546103176439935275522145649850077054123187127710902322395218865746018868931655077827232945814661770174533116204563091350463044408935779852529885422671895956217675416440571070351188082631292807903314390414443944056907024769579131703258636629648363955422065588579269578157382045862579068787112141993908748365321497063119207804125472359679854378447307438973129357678982206687185402906841823135096029400911818477862430816970095315927099770700007151443341028597801166753360943598535388040088953075934224684421231188996026434288443978430622181428546094725937079866652324524107702895318773669731855500645123151216767409127733685614414270490558097198)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [8478221253777267206093353429178286456668484439451125199123736684461415933229737958157274054770191,7339764534965310485271323345821285602474881947112956786054873061058970643248159950612227221702145915784117902,568963797081648124157179362858702581802661804698465251083291535166724156231345667422285209173170411650712,70273907754908035337754253172479010239559807892047164883351986074151387102595225724926442779546074778,76360477402573207041566246266757850974536143368629689404701140614940477855584882251755382025470580905536024329883,8478221258750621305664955613068200764550686771444425116003189760003596475290527070931216263921308,34238985495089327422093532638330525,625545030881872990389560292127590518700376228666874558694576079715907323953325084174931945265189180516273860544413344,8807603649199423508030416730928364825309997791061259640834081212721888844903221938341820294412728013435289251,8478221253777267287619126325423877589240243373761580818230636650941889492820711778105523211189924,4536101270715826118770638831269,568963797815975158644947618602205246526588218766430856253648272433629343539453506483618285141961784540838,8478221253777267495118550238694499788279129738284094047165155752474894073982181913262295995236010,26611551472500956390102677898510006,69453588510943373620175882857872405211056073717854870062945484336867945774091616954579099793773149880,109644420801002249976377767487699949224784487222348802881935861613690124707135696086496906627898261178,40888090232352581692427236532256144117193924801704042226062374862076021357172029722636594858921145326595194601147,7339764534965777740599489293782631330465656672625963237652672306368816771206744224299610286657788275088015036,7339764534965310485278783194345196701477007831244282695784228337994762706329355492733941034912242312700608189,7339764534965310485278285871123611921753936466886299159427346195621233253207143383204514523603322877486677694,895967350459632627597082755333292015989003925232770155920503465637783140387872930311823289551235481452223,334955235183432349224363921672242332608052631975559513915902974870126766957969604365170266220155256353883295179718337,492563259969010266074347863476289587102210772677227450064610599255025514735610777812933614003847360845464868231429826,492563259969010266074347863476289587102210772677227453356423182919567094183320123973805205270580193609515991346298563,60127351070435823495403804361703166900020664366761808936039875124074910037030225005240496801534061508765979623108,60127351070435823495297863073367039638770376141016863668352061942298099062592402351578821276823578520837460967109,40888090232352581692427236532256144117193924801704042226062362888358080613891287126420887333040628867415157096134,4753995645838190659735422779079,7339764534965310485265852425948124956456767095393960426298418603976077579184371130595837888068031516273393352,1366734840804053956537292051786639048031945,60127351070435823495297863073367039643293836045467323812236645208888309137179781529940926214558624164789446885066,40888090232352581692427236532256144117193924801704042226062374862076021357174023970357692468278173853725258530507,40242836246231177039593454716763852,454392566466253114336584761975802661954700591639157899128121239251746611390118071090627966137076118007277417943645901,492563259969041626329061417460294267821742945030803112241917180622113428312072190636800659700158823500083198601313998,610769278558213863328343264544588905694672224249364015919598864309676184861521175881837378085658834412970594434924240,3046582858290833409208941512148051374926487346097636912947806441165347704432888439531588071628502923991095895140396547796,4660951429520617020318488326625689550481514655376537122763001977155579940307733724014954309225588528422960854,139172305585572910955406547553787837657050064876996671392783785933679758925724068331398753402872774359,60127351070435823495297862576043803233507193890091658487212203752986499955337653165887489892437529367444881260249,492563259969010266074347863476289587102210772677227450064409731999493140951168032551390968678532085471242019127017180,4991683760158784831758849031909,4991683760158766779976407334630,1137859782614925112916348713518459838160803961109191351143703890293260021919628287857375501132258407988995,568963797815975158644947848334614919059086471908011761810837827601382591925532877674023219216672811499268,76360514105272211387500396478433152022101484991236874348114253905508328747620617573834982608608612912604414852869,3111309755280172168043959239684082807219959718677797491116836054822872460038278084262437600623280595912533129607231558120258106670856,8478221253777267287619126325423887462870385227024185935147837648092330604757234900860890117160716,70273907754914997984717938148335276091727705937576295769897073311549505551662814698614342161631657741,74556796699002082770026141793530869882195269226661686035262913751853832256307082585677113740623790794255007596302,9101171472046152681887956761720338328186959549558948551630238515807571344673539642258151348953544151061872399,8478221253777267287619126325423887462870385227024185935147837648092330604757234900860890117160720,374382192031066240462986460586720354954128091890668751665227796582821471926179822279888011253172614578384512287871147496819506961,4660955911744164781905674104127440127874404268215377461767689657914241064318743982761023837319667640743083794,38483182627592176467113230653382593995533996246474833118622033457011598427170899444811154095214588771961502023443,4697654129344748103895658160159798194872187699297552289777855309235714296471924348664406261418739650833530644,38483182627592176467113231648271900426635496691104262150616653521254200876747851765895584432750945832678904151829,4660955911744632037233840598501474310158244511628196574556770174824749772655085284174874814791826521937002262,4035080688742879906446992798482553451516218361008032361042775849611512285211160304609786436670146715214621037738032480023,492563259969059541006055933855417255967170354267180059822329933887673139452415552239568639432813756862246879253085976,38483182632078227770523155771900625293936738360988347085069790977814642720729047066247961633806887056865312751385,568963797081648116696966566301848072748961933918715633840933591797584533750269223051135633814302354423580,573444107586028821276325399715617055082183553092411507734811233294920764895098677395324783901528473845533,568964344695422245558267909209832050583011674762034905167000214482615820856722215240517515047087248621342,610794830756592010237132130927366991937270721901887887776465495728654736397238184221009237524479955157351579561082655,573444107586028821276325399715617055082175324966851495606902125568636058647596953141605194551979854118688,4660951429520617020318488083777255730217307150896804937093706214275226397081336375024445962847164935356661537,568963797548903444863096675091922855828935736752733042092120600124790526198141823585366734156456049884962,4660951431707867745101499886725536976387187514612612915234829057576559765355192298302488200700778537650601763,4697654129344748103895657978019761828907830653626218652441475187577167566888108335167342650217475050882318116,38483182627592176467113230156059357585747354091092584971801193356555447629823182004347177202055091759428126490405,568963797548903444863096675091922855828927508627173029964211492398505819950640099331647144806907430158118,4697654129344748103895657795894554087371427424751053522433407852868625246455979404902881918146183333289246503,2506665362241517185323719209036379768906756007349931198315627002874913874964162766357582414575563522601111712841541334087687848705832,186104251956814728986173456724032470827,281815159004974888111431009471082807085,1791347407939630929244617348974972888006455,74556796699002082770026141793591578285077323260127919219851148717686407470027461945716232878428131553167670361918,38182514128554680323519827988553443940544897407399876228485794877916617213345410230249278458813247672288070975351,6037057321083684177422037733459324878724287900545628123507251863212653834148521351494900207675094534885326723,736945473765008528647018686189876039907232424864784807384533144035277303119653373183332188498558850285477,736945473765008528647018686189876039907232424864784807384533768581368767576345377208892263919848660254640,736945473765008528647018686189876039907232424864784807384533411769445591086375112637399901546064564568030,222728102720663534345330518487859740907387409655107986761705028176855358163580610884006471092897758884972809682274932487052443634,1179482526586107178587278133166872849667390931618127219316727572307646280090136146082908502920457640774464397394908415891441480577349238364783023671673570820339380782612366126585580293808143319039]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 274069438507359840121598324145715925740412001454628089594115227761128890699785611801259889918374191948236511957432767246132896684024346605755687795686154281929614110328175516421090706987566694798319283711494222605756030602069890481686889685615948844022903451619196919616927930904913394999784954917140912003608704183567162391504847131385437147442650608672620246005708870925508240682560810317563729662646064341800363588928350738465510272250153771012381944797504918929199028443948437732956139406874009934823167579272723302074184351258260971223119370035416296648064938448151254478714293398727629182910678771424167395271261302253413339004937351630373061424173107405089574309643420529789351927479765867573507825396614897804525380674070501908249026331034041163956516980509974004130282431962976256214616938914249287037791570533648194932278252307636630829487335781831354237530901522832051154886501975804282777706945571450395669653413665596799974482293080785531713577998696559342860032257494958860008147530186902817903737526684050531970140060744701107050090298429518307053880001890762171814284165738928226278118592827168856962755881049639307403918052639737464894078973247860680772804713290174815560477496699272769097257518731933309053811950551025170119024684400836650977917948484613949679405790147218827669724786913623198061062404672040049942080737864477275248353390360263332009577578775101858332351099438046639369875249451011722492595292955490150658830748741534561468415562626183412488144168370643264976609300468652719454096823835060567322782151150022545573194685116279703388411843845326580247757102729832685889159544482802321740632781613797934771153101640912628516419305665538120697153880940754655216367858212240939954316302155287580248410749448827348644299342226531483720267862278566560191976222232582829169020571763745730863475194023195152485970819188340328463514726875499729561557727999947023107323900404899334063455847135412437585653800807120934439889339344069765691486654486433240728256798754205760531517018881752698354383259602373008873441363800020692097487176291586615890366570503807528418625550515636443201524379848456035512547353196968163485706645602124694914462659631313473716541886230085656587081354322264092149164441318312183691375390672260915094172137252821701072524607941151573126596243634128279213919132579139982946850308222707828545918521711446969984415437848468692644008698901638264205394845183670617552743203313451816629774707114114805258545781431944925816380878348180895229464769718594516260926331938168382096709546943794323938531033660532290108241103486256091970239955172368410002652574476450893992323685915237387188828009734370125941245160637769567378486898483658490903001109850385289029211667103930615172257716635447251402139399728634149032515599148615948127703329769041761399256856071913783594511392361154888545462332136815865985939105249394968425168454923312777450881844991277639091290884828784516223859624386889139004308973918287273669155025093846970056739109218035672861251251431843865201261417625571651502702327039132226900720557173273304878516606479271438977884859869847783005336364937960941458691233651962807180200740642888996284810157985651659964601293444238589753196326269333227264052625935476)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [568963797815901824353210435384063121689703306139934342820501842432812199137153078502130701143256082792478,334955235183432349224363921672242332608052631975559513915902876781429396344395933742578662749197395100530651749793824,4536115777825301100790985244707,592299588153633791580429285584561047843941459171117836834730673359286283100316384227211172856554928842532805765349417,69453588510943373377342278567103749169144936084983834303116519996669337998692079424886389287313063981,492563259969010266074314488678853444328630031599343095512717986294977355467659582543208071889524037257363252274381095,4660951431707867745101499886725534262068262920831558855002839630592371952338776854258708634217737286997623080,70273907754918976570609216441472519149712880504297099419103452093289029263477959974590442428635922730,72151925796941501508868754015481038083877224795801578408102858211473779585736481170113884455565549841056740262187,568963797682467820755985400508171316108237574091117617732782810566936698488767356097129197418701920518444,4660951425692861327158303347365144636607373141398310513671618523880084084810905520492448708047879844636246318,625545331550389954319671926292982033500804587876151883256958494186207599646666402495992342982215760331848443477737775,69453588510943373377379332940285387518213255546834934814003846495434098179501612410031296550619169072,69453588510943373377342271329656298311008123125562678882846027420554383599071386975822100620757811505,4660951429520617020318488083777248492769896724451866800329140013921291038553297608813640146745398865128702258,69453588576129521452058211028105165096204295518620894296323095144882434895084561277719417071098511667,8478221257755974832845382328757436268257045091243512814408494325122668521504208076906149512855860,312791155337428336575126085809072249758413625764463997621319305363561874322255046258125817899043215042195066988904757,9321347339181199526631240429350830891333738368152213081307867034766780454677906361896149675492686440375107894,9780047062378746573619765676394681374813951474792725187399963417400553815263293128529065687492326490084852023,75759250501384472633430338871375566663487659819736934109137984732475276846583280812999555102977671878897685348664,38483182627592176467113228663968164848046103231746155595079979437212280055594514776529148613601796349250565685561,9321351819491236721267872228466100743485683966757346940914882550235878224315941171090422067100425245341892922,38182514079275919992080821021615264863087600774331668920020219309389578984813834622452663097340683226543418360123,4660951425692861327158303347365144636607373141398310513662639057820323018610690076665155738078920855372546364,4660951425692861327158303347365144636607373141398310513671618158504674752085175969571240528977124930653110589,9761699073450826001526879109232264679287578954879781261477247052637534400451969054549390194685604519907279167,74556796699002082970295297766618759039041495550097984177106886992625344243010858085135855112353603411464218067264,5084119701715686570274836457424559090496409414142233638775103966416211745734308001715193145062163693201128563528517665089,72151925796941501508868751029477281951819784510485296435943004363965547941126885638370054953588768395754580590914,1137859782614904742556585450176132602471687978298300930896434733912926536881292144729075271711101661856067,74556796699002082770026141793591496762018746006527144365397812679117033087336226803557247660939415731953475895620,2562385144524212933223432894947919870020924420450587241799247428266506457652687983775550303478991922325946139653231984965,568963797081648111225378826582659257398360979174598451375564575580007453643639809423927051544046157807942,9761699073450826001526879109232264679287578954879781261477247052637534400451969054549390194685604519907279175,9486479239532017420133580601796014246391991156179587526628736391911103655321350877580987968312389437520724296,78915691732626489318413706355469089264459541016460947975294551436779565731782122514683504815695225276229440618825,189059384791186445414461791762006485368578334226856374489562756922122365011107668627356005935790242587830812233621924959866349817646341538122,2562385144524212933223432894947919870020924420450587187864543950126860122629496634707564191471534240238605287471085371723,69453588510943373802301091504034505609755828349815300300901429679076380203535514541114632372010205516,72151889094243864628509955381237604693720941297921717646305407221192054175688808723992124279139841174841948488013,655096535529137492824131122485909194774313752972262413791561902229191785770228131095007466056087740280806797148799310,72151925796941501508868750532154045542033142355103048289122164263509397143779168197906078060429271383221205057871,72151925796941501508868751031480911222275317830041856342589582642904299587929797167290903958804227006943824298320,9761699073450826001526879109232264679287578954879781261477247052637534400451969054549390194685604519907279185,84326733843337401075617744198728929975665838791885170409331086484680967061070756583723769933560748569691091485010,4660951425692861327158303347365144636607373141398310513671618523880084084810905520492448708047879844367810899,591068576128544786375659087868176146316056902880859443630044262882478712476491661510741943648199908183923393021722964,69453588567981377546883301944677523545723170821307252929470783952586296296169077390471525297406722548,1633829188361797481423285119052230555188382787042082959934734454733976262844238390475375100405,30506001937269170763403694930838006,3722383904491545512645302370105775406732907246707981509665800531509029483581528480267700737072147396893624015999589270008,40242836246231324289216501672100345,4660951425692861388273858789464779260809043608544363491859360751693712523508653420719233898520307966090002938,4660951431708335000429666502508965324442209287451915914804964833160606531759897481539182943215573742051770875,9266303372397704808732070841705398717916659770537470392497896151720719858729126661368876507690742199246504445,330047522103732358644613631]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 13529324035058162136456582043369506810458584905359193039437093238542501697069220667429094304275858363434499185150746529891884379445570757360843546021152546258482708169209566808861889968749998347386978082956772286949308611523827261551231466710508245206491853359397811686610276241335404673057573321723495843646829934368135229003426457737062870600752506951709619729350997728205989874175237194634824054711158844606578581845447271212925715464600975637109435352876890598889215887206048348229102395826769308335230711669808088595159828330061206254195451793020926826226564889138496637347310318720717951301869155918794779135916466979273677158944960947407159108649081049745800595366165845103422441623250678448938571840189721538526596561106156659490149091144782499172105453579847627642486166298853893392137027547431928632235912196061539808273180774501595254362358952829466686199975169073205067332588404931826013842066776768693561124815919777970640002679370705834395635023035470392236746540704537652295458071695638199631137044872973905493892047593601175696844294554831506273069145210050976901912535900727499846770059741255125866575680940086866757704576608339719683588643188262102464125983716513993024191868358508256836059843002164155900318226777999123595707620537484781348431702169373364646666768855437725536922923480363537917176541329943574215978973780280156073325757562267190418385347105483362476115568421952530672646592905495288503430289495591972084780770055157136055218000789846978182567970370509764949996124676435139561696748676579978920002186141632492417214470398002797803342823083926288113238159044150165524660613869197709926182820010269038805563492485985277374786404669278121647225177948764234922390006931490703810554206542260964463197120182848667590976017493955891272934880563358939977694011426984591094925950135564153543989045424427504269807477983856693697796813883020781038557536374319641600720997821146206909140654775908468645486213313954402076529382357727171139702630721423708868453906519161024788318452404414891164236359985788042493126709735846145654548476065289828613739579342908073807782765398077769024753244772965595372894248098223079763693595349505380411813739661082092940962356728516066553737361516041461159290745806878155499558920773229374963764349402049957506359746893037956557951720134139079442147768560661308909181388853640266869230480742206802063036544605357548682144657576935131939610526651241280719591975425251100601712823900338916739739569863862077842586019981011509881539261775582738555539855785780914635289404136105085346078814559532083483648736047746478828589427646022882152496610746154955044999050200323679530850117250980653837403743961447660835586992611599887808985680248564762346572548177671605710054225059858420005812296036515894080190432241933288619171308837955523554372475877300556615789485798420799776765620517578844621886997971653616103704511457451369773655586591921394362217890167339627141399832854238648200668774878303694276556305272340877858861269111744829920630784626893361922194207461190725206127183101108081954383370551051601772488)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [568963797815901824353210435391300569100121522952511095258793088641886020928417565054227213559777691026270,5568289090780399211173749251095382146397690675698473977224832674160959768737040581277033307396412916158021604804334306157,36601582959330547516271,591068576128544780360652804374825086299490539896601616884028344480479246564608499932228350225509405601322930599478128,38182514079275919992080821021615264874848176603217238342480934038131900243314168149003053633473407026957262111605,38182514079275920859862224494414538714031796409370007069515366495572039604991331126877084518748099433141467464566,312791155337428343683991343058243901145348476185599541126287748936934957458540633944378385721615414417272293839455095,4660951425692861327158303347365144638042990308009916789853629643326647976925938820522695039091744215270540152,38182514079275920859862224494414538709508336545349591086675054844598990603314352023187813671171011617766642926457,568963797548903444862428815953119916648707287463641692388020330663567723592838475550916705386078113219450,38182514110636175573416208499095258246204149985028892563513069041906168357057994122331514097377990000348722479995,568963797081648124156329378518490927999865905783099823944051956609502846204106909881664959840115725812604,38182514079275920859862224494414538709508336545349591086675054844598990603314352023187813671171011617765032313726,38182514128550852567932603622083403673613386361976472976266334601617308700419596890311246752311352164029374251903,568963797081648123659006156933711204928501547799563467061909583080049723991997380455153650920680511882112,4660951425692861433101083896138999203191114708820245933226252850358994096248852569802442883982711148444238721,38182514079275920826487427058150318676609582250475692194377194633976630189358712815587103627556926126872460379010,4660951429520617020313016860287958357186210113713903520447686399941437680004062470870288433708512382097146755,69453588510943374105843105914304740345726338910341960507825252266391915808552159472292242592635143044,4660951425692861327159795560011737952902888963874978245413071073548019658426198908126918173499723219925582725,371894615992552173485875525842189066104805874978361511639183021368943199056871376876519805454280577467128167536903046,4660951425692861327158303347365144638042990308009916789841655925385904696183342604815169158575285035233035143,568963797081648111225560981446745907759130055460830338134317937924375701219744771778518115629319298597768,4660951425692861327158303347365144638042990308009916789853629643326647978920186541620304396120271345334469513,4660951425692861327159298236775332689720638038669797105554881761948912403677013216795533787450569827345875850,568963797081648116696480854607391925873981774457190094588775020817439765008564788167851749743718809322379,38182514079275920859862224494414538714031796409366715056064446421618807452899908712640492470639961159169248183180,38182514079275919992080821021615264874848176603217238342382845340761286669643545557399582675612153674313832186765,568963797815901824353210435384063121622298501552314990989091348708498619603027992031254749640963280454556,152879637983541557536003960001718764446,8478221253777267383958144570870952181650984129943336062066533342975055557456551239692351151653794,2562385146327930429090186525033288951592695419720138211033532398021970585564645343963395116505424479006297479005018899363,173312846941669647129725993317502683623104319242096783224587261813521888655253366488523053615596836434640784011988446428675556260,20991059107636742175830215878199979005138508331594313148661516870952679862257087607557298469757251272374707306139714679063465,568963797081648116696480891660860481815164311807710597160636039818870372696068874146723477968197725045674,312791155337428336575126085809072249854756262733555616501603811640376526793229665476633015365414150454905884161196977,38483182627596004222761568586244525522308276978835763735997994212593085240838574195552772856508840382816327943091,69453588510943374591510328970736940670787227996869855757933248606877575815045659647518524896236913588,522114764616355401782363735774003021405125901848884755887630767532142296925329642088879818875457597397900738215134136,1524629845441123996691050647857741055673280,29857420399141067405472844320523203,312791155337428343684825737440074435269658721764078445634427535555211173038954763265575888645983235499070670648755141,8478221264719350075083031396661365799356369965211301476688122892561651122720991527630457633096646,69453588510943373620175885572191397201413790827293712718356325783378877564522068868145965544887141321,38483182627596004589929172087745329347647158325688649564759188172206900513656694781941855820446701604346806780874,573444107586085864750929243011982963510608280184129239095665075894768567145573179608249067097711995634635,573444107586085859280252092306079211256039984545067178534322545217262043947269389226710343057395333317582,573444107586085860275020115347424446143914767900217107697916150515966712525618477397583795670533175100367,573444107586085861766989824553263110578314791303204198492928171110682262502789318249292085022511742436304,69453588567983864284600737693251953422273397409622259181778859724069496884452461183712804674560181201,4697654129345215391817396500932523404652447570620956218108808944781662581639999550764965336785409642353247186,568963797548923816219449161657347106189672539209052639486001120261372354431923836317730212565426813125589,4660951429520783902469729110863688063656427582213244118904117367964176789331516404571873702033844121926484951,38483182627596004523142909571903451767430438960259592353011263692331649436469043332924710356135106545354069361624,568963797081648111225500273043863301545504641904582688980337264243919639419333187300463139361008709125081,4697654129345215379595180642740334116176546760713364913625760506108905827342865981131066099801323487323341786,4660951431707867745101500372414997541707202944967950170114018169624051702770159299728352121541269982151820252,4697654129345215404039612358754167151397895021625902846243381230100140834976551373383641696961363961524110301,620620080775840645785502517615563890253319923576086940720814293784167548588897884585118925588538795721232137767207902,38182514079275920826487426560827082266822940095093443645699231851419654184768760615705872617862994566089355150303,69453588567981377546764730846181989236929627517923552122677435068499817664136212319729292025239028704,69453588567981377546883301944677523545723170821307252929470794843616610114795946006923238592508707809,573444107586085859280251907032403830760135549095002954931959290230315131118939119434898559216803163259874,31567984894880999235578069972804776124408789677335823128406493938075678819009931573115269346573657104152683338739978759947237,38182514110636175573416208497577481474289901746699622623888825024840947238734865671017924982065653269315715187686,8478221253777267406190225704435661702976613251611414369894370398778043853032407369211672042521575,69453588567983864284600727741375379173544010790626583659462916924390633347533738329139895469852443625,568963797081648116696602315877318301070333285285430107648327292855590150017143210947617535992463347532779,4660951425692861327158303347365144638042990308009916789853629643326647978920186541622722543033515367622362094,20991059103942352807713126675900435490714760839787268986106108841194014495345251339070250921577549120115102406089175759700977,171958756179495754351312837131467438538887237008903073011092585809263618233836227439233669174524890346877944218593317102704247796,315254232085248548634925408537402439018239724765903805692904609704232518953397555458587854487949070557449023675024374,8478221253777267287619126325423877589239924602714996728135015070848287649759224893395332457677817,69453588510943372952368629767855660609474214788775516986349473978179577961322224057309282443242619898,20991059103942352550814401193356580934636641678851757497185777848277399687306465402045721811727109841698690147825182490870783]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 14966334866247155488324216027190341927576147893391047156489735112307171252409969057516826798629395185345773542789694949493081293357774000031654112128271691209599937888271497689509348206986058796868773257153737726524127677302939750067745626544333041988495465525109459697726663452747259915143388343314236905261038924070300952350432054963993222605686016013387039828746844178875353378572704973837461078726428837449029869126616568784295607249463677222255579783820846723479785056696794449977282440889733185240447948560569078382644753166675317098413157835014199495238139217423051672882793972638764775839471976929499118839252275967896817632965182076827272396176419067820127219718266569384201298799241034297339155434227281605045021681454295828928445093770284149083139782867153264840214118164759086050565279607583384862495271598167915184492970623951509085405469345065935347719283463963771523621102941687093487514285009120308295073009578004680927625761439331062632130599529055948165121117199504995020504920647599807312435925102410803547632811211634533989107871505775691245104066799459287990245098211589926251632987218949727980290938159620735468706337058947353906614248625389847653990561693179015314680871962355858161018464745383439457128569692696577417550315113753673165847484796209874936549752886856470506355973766821103792180013132619695292110280187518655999223040002143012349383292522534061768039355941983164583549236390676813717703192135674019384824980757224767860801511956057573021658003742659676126271721044357653242479140693308514598762164405525544601467800611186136878084537569514657273465592340119642459902076153571720497114113915887835327722850668253895820505316379746949982039697974739352054531412337586628401960674364008499159331988702523833433970511830351794045732733031563276126558008920150848760913923890468372008012684669565318789004663132305792674133961488747949624643743326838792131161464391516836864498531157594733898378913181365335425980179607058802517325920923752709625603893412895803643248793574794283991650624683170540771666963036552875750566078279101040903804660921430221334082757024017372030993451751436754291920306529807077034919639092329082487800523159076569255538975676665090090875325578488043277581707603141709251173242099017170753270633204306278167442367525105510263904628245842371208275587891472217687480461276941679225735572281441066837298680093846140562479181617157401477863384816315894996107270936069112788501762254103761215066076170968694133561614953817396220597597152369019722680752859316623128579300657646339463756823881441870479082528366390911771704659606275866108144791965613580130943094719109630584913894378624290392254549206035105335912076722846867871990323635916552163338715700293571289313560854140163953965805825014072496954538957905617413152801645102678949005715588992536900264409294994011914296978779790611199267358516018375095674632144025357362265202786655781034634226290511441055490935464791078164939308769060890446202979819676303811463245317758252851051183506502773235724283980458539888111744839596455796057857175918476226291552663608338336239031222681533849483886983732051190831616320745456477156821188624627771568334755137584292968120653224699008910)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [8478221253777267206099686250958942945492457859957948850872738522726999262856716803870762016556119,17363644250171410975505425225270398,8478221260739914251304102181689729757137970131845883273222252468966806048036946158091111011304673,65538393181152750826152888547801287467834412885560550114037302089917203464230988726761893833732791960853727528165,76360477402572386522163121597606264489792020100936835778146494105945718256021128439322737552609877765678132479206,75759250501384473100697874334213180612536899672428553616538789597589909463436520558887904603737427382269791814890,454392566466253114336584761975802661954700591639157899129126041443973325632510800813928312630877367784866212890133740,4660951425692861327159298236775332689720638038668993538441056260034784447234912917671376678708004092939191537,30507051717676777895601103960851703,69453588510943374591510328970736940670787227996869855757933248606877575815045659647518524896236913912,69453588510943375441672530354035795992340570751959341485988213363722682503272359398133306569078719737,568963797482153849992389642729012609165249182639292771637233934517770929551270071832875186573526947710203,568963797081648131617452867825676592367659159795497263947716730991781227501618092083784146368766608000252,4660951430614309140468927008809135722324917570799296982210434375868293772950404356995132409750822541102007550,38182514079275919992093045227616194366364003771571182849239911617511232586163407449469845803778464776189668082945,591068576128544780360652824746179799851871564699538330574437637014433370745658271319154113062774010163645802791159042,591068576128544786375659087864694579926487807551602702792682476662705511308898783637048560392989803717958235007862020,72151925796941501508868751031480725946790464949139621640174440979360213683617156174010308333797657738473491252485,72151889094243864628509955379719827921806693059592447706681166205685686806901482064322087416890252074937246401798,72302195819535374948782859342013929387978376795116344864685754333572110702009031209256334191361364714692261561607,152879637834977870275556307332489528585,38182514079275920859862223002201929172376793251209350734539343501167317231046318068983571190754206880916415038731,171958756179495754351092634385754980742863878371338999638189402028201821340988394726586289378677335002683446922174339303174423821,312791155337428336575226234654765608945519532231485328107174066605927882841710919846785007272238929364176023918331151,299846810304397763133064466,38182514128550852567989648089754982653884967439715521034156357399949713110774002226118684825008732356639851660564,8478221260242591014894315539534347508991149291745427702369505818921728370976024492949949275817240,36030374947663861940237904685016462614749435302405104290543416776506325822248090811858998839157197110995388867860872546075934,140913745701670062297815130476147033376,312791155594304672812638645347207918044381173527653112335344740399891504197331289939492056259298106907698641326163355,69453588510943372952316751291828522654673729085304828424282792045768842454269911377090250458192266748,2562254140634358745605466083701045352053315177250237509168847260607667585832976734904004453704212735866779413391187480123165340976639]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 774123174012010440987712674651651606208603652805094540649237634780213757478330623733939047339276821487173614888937681093697635979851644372072874789105587237006264785636844750307450673508431905245293171803624616906900666098606049350491164241088278021635041615422841920274716646459207345980410792021151975100789292589563735300540752592168007436825050142708320668612940218849115158201939598164687635685671268285975597859649068120899988474147939978672835980900378089785318474148800804266554600310577648028779830606644770310537167481586163659405491227998186463157774862193178258189955455106784865323759289152605572866995832402879631801450433396449104451619251471703139245878636735140980284147722231042412256632276581798159787525810545372867539820878011809707147949528690434509674424355447343827737674185630665374187400823502278070161385102327052517415356161782785893379074217873311817714920266331320356081083971459506081285457428285966436184772428969368100159255334136503038206994972580370888777316751919584201734298482753285720323085626874299980689118896620426729164121896143960898310985809803108083185925460247891161193633879185510140740500024795805011779996832570461238088775311064256022946959897525006457211928033195954708897289081149523621180742759379107855760071834151375198435513844138183324059852075269521589151809453902987116495823980848744828809782124316363423881555787192228536041481825444646756459086192043417278619674964385271425770202262227730914370085682712683045093797848702336509120493432182623381478733379774271920533572074861878167336634409583385199668964847822197370267692301803246456889450894609908662195810569731512240856755740817538838264015653205390075271726921857727993192621069482944618258245478181321888919946799171552354783793032630623182019451859297119836471276543053604305262254985594782783622036471749082355186813250846847176496241084884833002949814239187270068160864327996638887456453931848930046919274565817225804973330307480445367787259070114938857870570855522694900311942448485313257213595120949440214227125193728581264663239127264828359160780229352698151488365782445326358358065348332212614557870362502603716633655443833012370186391446182186249885342168687652447130299549587184158821153851350620684281057069236313189453666894884519480858279364629759324845961355101146600251338137639835005518019849018534525723446414835171161104880314376917576378757051031214272052741301302367825018531324600581363484340131238700289318791659257523053122055974743685840764119119764898355930787238116558751740296685043260515199765921487434483020560602708212004668579196447544561399393165578085570060219758529568469865218698737601688433113232394928999851143774428071635094815142870099867730591567249105870227401120092190487456091269094961000644592039787790415336839453410966594662617692591939498524428879561498921115187243797358789854702444124249005196011499312907529796383989292520661948940725636639428389898809638671966734926088272085818008650953354570745306887686350109769291984186785540509818917504882654932490724293448698392)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [591068275460045739036753583005582290710220248310329202178126929873347440833362973318282115615419371922718171016054273,1524607248402738305877448117557132540528140,1408686130622429187626864146515445691515960476355858045434414941237375667807631452028645233282208641336576333878953822879940847191618,20122051956273055667550300398208638,568963797815901824353149726988418515066655289767579569318089015081138488721057863422964565951354559907483,41979616403328617031128690234669580666494777566216023348122349213195103275141572626085525258324095670524773163562398572988067,75759250501384473100677502979196278903280390570117631695404245054415196369030930673075215626377392401014579119827,38483182627598191473486351100724244808984644310481594989572559413816811289136779943185938028472159013694450288412,9321347339181466525010730543111123031599531739144335097537737290983666493584235489070081639907478610276108065,1034939117892732813243817557272740046004559533079040403267392815674323884099733072800307595165,5648984399470725208213645109839965247514042907594117097643750598487813647282010337771638851187926212509678142042990036957,1034939117892732813243817557272740045661268557841676030513146565093706396660357204422724536289,1034939117892732823195694131521469432280264233729857999039918831890660113495999132494546978787,69453588510943372952316751291828522631635861715634252302041527767857573456926817025937267368191444968,8478221253777267206093353429178286454057112025836452414098367581140786352985278203106293635467258,171958756179495751945964833598597550327778843012957975290723481702786241119240962596662050401267375293957875318778477168663054335]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 184961305353722556653453576792714841036344894319314382063797084512712878135454441850955604973349865574035985872785087697450455384937982666003044872307314540124005753124929368710028101877963462146313495428987434818322659288594883324526288036366274918806504593478429607641995314538937055346664766344630725577155656951804934553766724883563250924589862489660984251079088007120700552088380921236150306622790581823001365428960979094474878558798931708323828348616112868217121906709332277271441474102016707658129628775454965088696291903724270703612498536377348427066785829020865797934488532272512313177221098165840972908312551785659282893065225507129522712513620429717195082404906729132713701662423369325424887987366648677586726919240003175784502229743083682389433213239949882875986235395009835785591918685472112855477112253562484987591273169794752673902160160405863295512411000050823488221694344676162435421623511815541856174357610000606353184409580185390959739578223085195078633566699289257507666474545141980834086533624962373110942738386120642833288399389083814876727954221003588732252880493284403601375988236528140554718419701519126578916121807314113000352960053162576914884874249278650089358725175455240026613412924954086942097634062924763472857764413580076738026457823155282503057355363436952662372093615554620442046776397926202256921322915351388166991150420464130996969012980548788103751946951882982884398877413889236771855022504819114616150592630722309826803681922885825651987098909571660268976298941193074204746055019790657483891225465668255639912138451965042846155062882980770853977688360296280681692433289142815209610087085704803172493582896623619702224636789434904107589267836437568050579260623544398899496580732870602383852264908192003122430373526297212705701853867750352274922554952397177079919983942950453544197032489005351957355183462103777651703042035222557981120065323467379019471062432233214482152021714148684331295263741352213339326166108576482691455397467854371888375281083567713564977503090203721700678944972548222681947677049095770506584228572938230210127617222269569831244663245534723189923346014885230049562615332445756458242652647056117577803922008748917019761529996385609524614229630106636698558119713562562631054939521386311236350112630993930351756862930134075229579323988537567088699039975258584883658004246232968706515622321684130945400049495097847176057999203326745632609336912888333133228344458787352575433373710498373401509343712409398074906562378588076605654848214673015878332247423018002102444260096865774237390259222941080606563181202504872882880810471526531422080615990958141613799459231715035316291119164184298755140784520654607263624381666368437676608626318834290303535653072380537640191831372532328414617803303195619523913168188490912356055360694725263769434963063299045066010014780431973415788203098179805769167042250008638693153353712079624602)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [126335341539640235991676947909270025105135322002086924549814351762460434042352116290406518]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 119 s28 18432 (Replay.Compact.unpack 119 18432 10515052614385961852038592242820864153208199396945826900008024754550088758766797760991021660805003161882830638556290065101745522764366130146765580140649999082500171204735238878735602695449421647110466584811953976077024116245226619150418179947905126260016827422178443591669802561480328896542381159062370684818761671400072505043264179383009026229688458902335282134982654819252473765585724213956860214195030249275514349440914567213351470372853037194424660070794971547263931173364784687769237453387139019799123921034646304671222079464338744118902648642289004323978115647727511588375399609115191156880922053343735745332542900954277700726517433180064)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634391880183488720757381371855710418007222302972309036859400 := by
  have h := step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))))) 18550
  rw [show get s29 18550 = 32566525367594646634391880183488720757381371855710418007222302972309036859400 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634391880183488720757381371855710418007222302972309036859400)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634391880183488720757381371855710418007222302972309036859400 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634391880183488720757381371855710418007222302972309036859400 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=64 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b32,b36,b38,b49,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b32 b36 b38 b49 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127
