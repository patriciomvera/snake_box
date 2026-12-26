import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 37934023614467) (leaf 37934560485379)))) (.fork (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4374789) (leaf 8246941245443))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 39033669476355))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 13745036271623)))) (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852209157))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133852274697) (leaf 653673445696395303623195672580)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (leaf 24740957921293) (.fork (leaf 17043571204103) (leaf 25839664226311))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260111) (leaf 4342031)) (.fork (leaf 4374799) (.fork (leaf 9346855575561) (leaf 18143082831885)))) (.fork (.fork (leaf 44531361898509) (.fork (leaf 79715733987341) (leaf 79715733987337))) (.fork (leaf 79716807745551) (.fork (leaf 79720028971023) (leaf 79716807745545))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 53331750035473) (leaf 4227345))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (leaf 4276501)) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 30238650343447))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 31339772583959) (leaf 4260119)))) (.fork (.fork (leaf 4342039) (.fork (leaf 4374807) (leaf 693292364427837485998026162184))) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 693273020434023940974270644232) (.fork (leaf 53332286906393) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85214231765019) (leaf 85216110813211)) (.fork (leaf 85216110829595) (.fork (leaf 85216110796811) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51129505521691) (leaf 18144022454287)) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 708149458509379421723259224078) (leaf 35736342749209))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241)))) (.fork (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 30239724199943) (leaf 56628540137479))) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 34638307647527) (leaf 4210983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260135) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4210987)))) (.fork (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243757) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (leaf 4358447) (.fork (leaf 4374831) (leaf 35737416622125))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 98410250559539) (.fork (leaf 31339772813363) (leaf 99513654485013))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 762625468075538427215415115796) (.fork (leaf 66528305684533) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4374837))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34638307680279) (leaf 65425170161715)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 65425170161703)))) (.fork (.fork (leaf 65425170161687) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 35738356228151))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528439902263) (leaf 4210999)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813337) (leaf 66524279136309)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 66524279136281))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524816023577) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738222026797)))) (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 34638576148527) (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211007) (leaf 4358463)) (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 4227393) (leaf 4260161))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 55531042054213) (leaf 46734143692805))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 44535523123271) (leaf 4211015)))) (.fork (.fork (leaf 4342087) (.fork (leaf 4391239) (leaf 44535120453701))) (.fork (leaf 48933166964745) (.fork (leaf 57729796874249) (leaf 812149115899509319876720754696))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 62129454063689) (leaf 66527500640329)) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 817101480593356629586108497930) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 61029271330887) (.fork (leaf 52232104501263) (leaf 827006209981051255601953816590))) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 4211023) (.fork (leaf 53331750412361) (leaf 62127843434569)))) (.fork (.fork (leaf 44535523123217) (.fork (leaf 62128917192783) (leaf 53331750412305))) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62128917192721) (leaf 836910939368709853920291733522)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4211027) (leaf 117104230178837)))) (.fork (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863304062557166928214507588) (leaf 4243797))) (.fork (leaf 4342101) (.fork (leaf 65427317907527) (leaf 52232641372183))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118203876040775) (leaf 65427317907479)) (.fork (leaf 118205486719063) (.fork (leaf 65426780905495) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 53332690018391)) (.fork (leaf 4211031) (.fork (leaf 48934106603545) (leaf 53332287348809))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 52233044189211)))) (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 68725987057755))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057693)) (.fork (leaf 68725718556701) (.fork (leaf 70926889394269) (leaf 53332690034767)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 866625127531762202371785605150) (leaf 4211039))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260191) (leaf 4325727)) (.fork (leaf 4391263) (.fork (leaf 53332690051105) (leaf 53332555735073)))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))) (.fork (leaf 124801482793059) (.fork (leaf 124802288099427) (leaf 124802288115811))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 57731139264581) (leaf 64328745918563)) (.fork (leaf 64328209031237) (.fork (leaf 881482221023039860632889884708) (leaf 4243813))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 56631493189671) (leaf 66528037642343))) (.fork (leaf 66527500755017) (.fork (leaf 66528037642341) (leaf 66527500738633))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528037642313) (leaf 70926621089897)) (.fork (leaf 61030211084387) (.fork (leaf 67627415068771) (leaf 61030076801099)))) (.fork (.fork (leaf 67627146567723) (leaf 62129722712109)) (.fork (leaf 68726792478765) (.fork (leaf 62129722662957) (leaf 68727060930605))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 55, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68726792429613) (leaf 62129856929871)) (.fork (leaf 62129856897103) (.fork (leaf 69826572574799) (leaf 62129856700463)))) (.fork (.fork (leaf 61030076637231) (.fork (leaf 61029808201775) (leaf 69826438094895))) (.fork (leaf 906244044492249402425136169038) (.fork (leaf 4211055) (leaf 4358511))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 65428660183123) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 68727597867123) (.fork (leaf 66528306159669) (leaf 68727329415221))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 70926889590901) (leaf 66528440377399))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 926053502972486242928262037558) (leaf 4325751)))) (.fork (.fork (leaf 4358519) (.fork (leaf 66528306077785) (leaf 66528306077753))) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 137997233135739))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875)))) (.fork (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (leaf 68727732084829) (.fork (leaf 68727329366109) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [58, 54, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757)))) (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 69827243532351) (.fork (leaf 4235779) (leaf 70927023841401))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849)))) (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 80823031193603) (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4538757))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407687) (leaf 92918464454791)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153))) (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 85221614641283))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 88520417992841) (.fork (leaf 114909770817679) (leaf 88520417976457))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114909770817673) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 134704470073493))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4522391) (leaf 87421711769627)))) (.fork (.fork (leaf 86322065858587) (leaf 102814874558491)) (.fork (leaf 120407060602907) (.fork (leaf 87421577486363) (leaf 102815008776219))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 103914654638235))) (.fork (leaf 121506840682651) (.fork (leaf 88521357615255) (leaf 88521357615247))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105014166282395) (leaf 87421577519247)) (.fork (leaf 105014032031887) (.fork (leaf 106113677910161) (leaf 106113677893777)))) (.fork (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936)) (.fork (leaf 1030033819615609698666218192928) (.fork (leaf 1030033818471898054197563752480) (leaf 4424097))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489633) (leaf 4522401)) (.fork (leaf 4538785) (.fork (leaf 4571553) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125906229502117) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))) (.fork (leaf 4571559) (.fork (leaf 101716168335497) (leaf 128105521160359))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128104447402121) (leaf 128104447385737)) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643)))) (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506027) (leaf 4571563)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4506029))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 96218744414351) (.fork (leaf 96218744217647) (leaf 105015105872015)))) (.fork (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 96218475782191))) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)))) (.fork (.fork (leaf 140203773124783) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 106114751783085))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4407731) (leaf 4522419))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555187) (leaf 4571571)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522421) (leaf 106115288703145)) (.fork (leaf 136901614280873) (.fork (leaf 136902151184553) (leaf 1089462195056333739223231430712)))) (.fork (.fork (leaf 4473273) (.fork (leaf 102816351084699) (leaf 138001260109979))) (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 106115557138605))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557073053) (leaf 103915996946589)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551866543) (.fork (leaf 140200551768223) (leaf 141304358510783))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141300197744829) (leaf 106115691389089)) (.fork (leaf 106115557171361) (.fork (leaf 141300197728417) (leaf 141300197695649)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)))) (.fork (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4473285))) (.fork (leaf 4587973) (.fork (leaf 127008023109831) (leaf 1124119076801860423673539772486))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 122609976598727)) (.fork (leaf 4587975) (.fork (leaf 114912455614601) (leaf 128106595147913)))) (.fork (.fork (leaf 114912455598217) (leaf 119311039013001)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1134023805746833191920087416906) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4538827)))) (.fork (.fork (leaf 4587979) (.fork (leaf 112713566560397) (leaf 1138976170883411369896294056012))) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 97, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (.fork (leaf 4538829) (leaf 4587981))) (.fork (leaf 113813078204559) (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 132507191877839) (leaf 4407759)))) (.fork (.fork (leaf 4489679) (.fork (leaf 114912858317001) (leaf 132505178595533))) (.fork (leaf 114912858316945) (.fork (leaf 132505178595529) (leaf 132505178595473))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (.fork (leaf 120410953392339) (leaf 119311441764563)))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158778375661147563935220793428)) (.fork (leaf 4473301) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)) (.fork (leaf 4407767) (.fork (leaf 122610379350171) (leaf 121510733373595)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 138003407790235))) (.fork (leaf 121510733455565) (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 122610245099727) (.fork (leaf 140202699612375) (leaf 140202699612367)))) (.fork (.fork (leaf 140202699579599) (leaf 4563499)) (.fork (leaf 129207986053219) (.fork (leaf 133606032564323) (leaf 127008828317795))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 132506789404841)))) (.fork (.fork (leaf 128108608430249) (leaf 132506789388457)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 132506789159081))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 131407411962059) (leaf 138004481728715)))) (.fork (.fork (leaf 129207851638955) (.fork (leaf 132507057873069) (leaf 130307900154029))) (.fork (leaf 132507057823917) (.fork (leaf 132507057627309) (leaf 130307497500845))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452495)) (.fork (leaf 140203773255855) (.fork (leaf 141304358904047) (leaf 141303419363561))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 134706483716275) (.fork (leaf 138005018599603) (leaf 134706483601589)))) (.fork (.fork (leaf 134705544077493) (leaf 1238016210762704572061983604852)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204310421719) (leaf 4497955)) (.fork (leaf 140204713140347) (.fork (leaf 140204578857083) (leaf 140204578791643)))) (.fork (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331))) (.fork (leaf 4465183) (.fork (leaf 141304358756543) (leaf 140204310388927))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4432411)) (.fork (leaf 141304358904001) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1368103) (leaf 1400875)))) (.fork (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349))) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1810525) (leaf 1826911))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 44 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543))) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 99515533533201) (.fork (leaf 118207231483921) (leaf 137998441078801)))) (.fork (.fork (leaf 99517546799151) (.fork (leaf 138000454344751) (leaf 138000856997941))) (.fork (leaf 138003004481621) (.fork (leaf 9663807499) (leaf 9664815120))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 42 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 12885426187) (leaf 12886040640))))) :=
  ⟨⟨⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩,⟨(jointC h 4 0 16 0 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩,⟨(jointC h 4 1 26 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776))))) :=
  ⟨⟨⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (leaf 131951059927056) (.fork (leaf 10201751576) (leaf 11678146606))))) :=
  ⟨⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 37 0 (by decide)),⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩,⟨(jointC h 7 0 55 0 (by decide)),⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 13691412556) (leaf 13825630286)))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 10200834072) (leaf 10939990040))))) :=
  ⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 105563317338136) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976))))) :=
  ⟨⟨⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩,⟨(jointC h 11 0 26 0 (by decide)),⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 32 1 (by decide)),⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩,⟨(jointC h 11 0 41 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13690830883) (leaf 13691543628))))) :=
  ⟨⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 113261375242286))))) :=
  ⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131953073193006) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 13087703092) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 131953475846196) (leaf 105565330604086))))) :=
  ⟨⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 131953610063926)))) (.fork (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 112163071557696))) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))))) :=
  ⟨⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131954281152576) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 131955086458956))))) :=
  ⟨⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116562057658446) (leaf 131955220676686)) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2236427)))) (.fork (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2531339))) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179))))) :=
  ⟨⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695307) (leaf 2891787)) (.fork (leaf 3022859) (.fork (leaf 3088395) (leaf 3121163)))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891))))) :=
  ⟨⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3776523) (leaf 3776651)))) (.fork (.fork (leaf 3792907) (.fork (leaf 4071435) (leaf 4071563))) (.fork (leaf 18858770448) (.fork (leaf 20335165456) (leaf 20737818640))))) :=
  ⟨⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 38 1 (by decide)),⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩,⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543125008) (leaf 22079995920)) (.fork (leaf 23690608656) (.fork (leaf 24764350480) (leaf 25301221392)))) (.fork (.fork (leaf 28522446864) (leaf 28790882320)) (.fork (leaf 29327753232) (.fork (leaf 30133059600) (leaf 30938365968))))) :=
  ⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩,⟨(endpointC h 7 0 47 0 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 21 1 (by decide))⟩,⟨(endpointC h 7 0 25 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354285072) (leaf 2236563)) (.fork (leaf 2629779) (.fork (leaf 2891923) (leaf 3022995)))) (.fork (.fork (leaf 3088531) (.fork (leaf 3481747) (leaf 3530899))) (.fork (leaf 3580051) (.fork (leaf 3678355) (leaf 3842195))))) :=
  ⟨⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 59 0 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 18321965080) (.fork (leaf 20335231000) (leaf 20737884184)))) (.fork (.fork (leaf 21543190552) (.fork (leaf 22080061464) (leaf 22482714648))) (.fork (leaf 23690674200) (.fork (leaf 24764416024) (leaf 25301286936))))) :=
  ⟨⟨⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 11 0 7 0 (by decide)),⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 31 0 (by decide)),⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩⟩,⟨(endpointC h 11 0 47 0 (by decide)),⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569722392) (leaf 26911899672)) (.fork (leaf 28522512408) (.fork (leaf 28790947864) (leaf 28925165592)))) (.fork (.fork (leaf 29327818776) (.fork (leaf 30133125144) (leaf 30938431512))) (.fork (leaf 31072649240) (.fork (leaf 31609520152) (leaf 33354350616))))) :=
  ⟨⟨⟨(endpointC h 11 0 61 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩,⟨(endpointC h 11 0 19 1 (by decide)),⟨(endpointC h 11 0 21 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 25 1 (by decide)),⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩⟩,⟨(endpointC h 11 0 38 1 (by decide)),⟨(endpointC h 11 0 42 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34293874712) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2301987) (leaf 2531363)))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2891811))))) :=
  ⟨⟨⟨(endpointC h 11 0 62 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022883) (leaf 3088419)) (.fork (leaf 3088547) (.fork (leaf 3121187) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (.fork (leaf 3481635) (leaf 3481763))) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243))))) :=
  ⟨⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 1 59 0 (by decide)),⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩,⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678371) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 23690854446))))) :=
  ⟨⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764596270) (leaf 25301467182)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 29327999022)))) (.fork (.fork (leaf 30133305390) (.fork (leaf 30938611758) (leaf 31072829486))) (.fork (leaf 33354530862) (.fork (leaf 18322194484) (leaf 21543419956))))) :=
  ⟨⟨⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 38 1 (by decide))⟩⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080290868) (leaf 23690903604)) (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 25569951796)))) (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30938660916))))) :=
  ⟨⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31609749556) (leaf 33354580020)) (.fork (leaf 18322210870) (.fork (leaf 21543436342) (leaf 22080307254)))) (.fork (.fork (leaf 22482960438) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (leaf 25301532726) (.fork (leaf 26912145462) (leaf 28522758198))))) :=
  ⟨⟨⟨(endpointC h 25 0 42 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 38 0 (by decide)),⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩,⟨(endpointC h 26 0 59 0 (by decide)),⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925411382) (leaf 30133370934)) (.fork (leaf 30938677302) (.fork (leaf 31072895030) (leaf 33354596406)))) (.fork (.fork (leaf 34294120502) (leaf 18322292800)) (.fork (leaf 18859163712) (.fork (leaf 21543518272) (leaf 22080389184))))) :=
  ⟨⟨⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 37 1 (by decide)),⟨(endpointC h 26 0 38 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 62 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 11 0 (by decide)),⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 26912227392) (leaf 28522840128)))) (.fork (.fork (leaf 28791275584) (.fork (leaf 28925493312) (leaf 29328146496))) (.fork (leaf 30133452864) (.fork (leaf 30938759232) (leaf 31072976960))))) :=
  ⟨⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 21 1 (by decide)),⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩,⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31609847872) (leaf 33354678336)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363))))) :=
  ⟨⟨⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2891843) (leaf 3022915)) (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099))) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3776579))))) :=
  ⟨⟨⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩,⟨(endpointC h 32 0 31 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 18322391116) (leaf 18859262028)))) (.fork (.fork (leaf 19261915212) (leaf 20335657036)) (.fork (leaf 20738310220) (.fork (leaf 20872527948) (leaf 21543616588))))) :=
  ⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 14 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩,⟨(endpointC h 37 0 25 0 (by decide)),⟨(endpointC h 37 0 26 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22080487500) (leaf 23691100236)) (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25570148428)))) (.fork (.fork (leaf 26912325708) (.fork (leaf 28522938444) (leaf 28925591628))) (.fork (leaf 29328244812) (.fork (leaf 30133551180) (leaf 31609946188))))) :=
  ⟨⟨⟨(endpointC h 37 0 35 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩,⟨(endpointC h 37 0 55 0 (by decide)),⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 7 1 (by decide)),⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩⟩,⟨(endpointC h 37 0 25 1 (by decide)),⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354776652) (leaf 34294300748)) (.fork (leaf 18322407502) (.fork (leaf 18859278414) (leaf 20335673422)))) (.fork (.fork (leaf 21543632974) (leaf 23691116622)) (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 26912342094))))) :=
  ⟨⟨⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 62 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩,⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28522954830) (leaf 29328261198)) (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 33354793038)))) (.fork (.fork (leaf 22080553044) (.fork (leaf 25301778516) (leaf 26912391252))) (.fork (leaf 28523003988) (.fork (leaf 30133616724) (leaf 30938923092))))) :=
  ⟨⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 35 0 (by decide)),⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩,⟨(endpointC h 41 0 19 1 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354842196) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 30938939478) (leaf 33354858582)))) (.fork (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 20738605168))) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 23691395184))))) :=
  ⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 19 1 (by decide)),⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26912620656) (.fork (leaf 28523233392) (leaf 28925886576)))) (.fork (.fork (leaf 29328539760) (.fork (leaf 30133846128) (leaf 30939152496))) (.fork (leaf 31073370224) (.fork (leaf 31610241136) (leaf 33355071600))))) :=
  ⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 25 1 (by decide)),⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩⟩,⟨(endpointC h 55 0 38 1 (by decide)),⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 37934023614467) (leaf 37934560485379)))) (.fork (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4374789) (leaf 8246941245443))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 39033669476355)))))) (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 13745036271623)))) (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 653673445696395303623195672580)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (leaf 24740957921293) (.fork (leaf 17043571204103) (leaf 25839664226311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4342031)) (.fork (leaf 4374799) (.fork (leaf 9346855575561) (leaf 18143082831885)))) (.fork (.fork (leaf 44531361898509) (.fork (leaf 79715733987341) (leaf 79715733987337))) (.fork (leaf 79716807745551) (.fork (leaf 79720028971023) (leaf 79716807745545)))))) (.fork (.fork (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 53331750035473) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (leaf 4276501)) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 31339772583959) (leaf 4260119)))) (.fork (.fork (leaf 4342039) (.fork (leaf 4374807) (leaf 693292364427837485998026162184))) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))))) (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 693273020434023940974270644232) (.fork (leaf 53332286906393) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809))))) (.fork (.fork (.fork (leaf 85214231765019) (leaf 85216110813211)) (.fork (leaf 85216110829595) (.fork (leaf 85216110796811) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 18144022454287)) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 708149458509379421723259224078) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241)))) (.fork (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))))) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 30239724199943) (leaf 56628540137479))) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 34638307647527) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4210987)))) (.fork (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (leaf 4243757) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (leaf 4358447) (.fork (leaf 4374831) (leaf 35737416622125)))))) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 98410250559539) (.fork (leaf 31339772813363) (leaf 99513654485013))))) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 762625468075538427215415115796) (.fork (leaf 66528305684533) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4374837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34638307680279) (leaf 65425170161715)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 65425170161703)))) (.fork (.fork (leaf 65425170161687) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 35738356228151))))) (.fork (.fork (.fork (leaf 66528439902263) (leaf 4210999)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813337) (leaf 66524279136309)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 66524279136281))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738222026797)))) (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 34638576148527) (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 4358463)) (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 55531042054213) (leaf 46734143692805)))))) (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 44535523123271) (leaf 4211015)))) (.fork (.fork (leaf 4342087) (.fork (leaf 4391239) (leaf 44535120453701))) (.fork (leaf 48933166964745) (.fork (leaf 57729796874249) (leaf 812149115899509319876720754696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))) (.fork (.fork (leaf 62129454063689) (leaf 66527500640329)) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 817101480593356629586108497930) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 61029271330887) (.fork (leaf 52232104501263) (leaf 827006209981051255601953816590))) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))))) (.fork (.fork (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 4211023) (.fork (leaf 53331750412361) (leaf 62127843434569)))) (.fork (.fork (leaf 44535523123217) (.fork (leaf 62128917192783) (leaf 53331750412305))) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 836910939368709853920291733522)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4211027) (leaf 117104230178837)))) (.fork (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863304062557166928214507588) (leaf 4243797))) (.fork (leaf 4342101) (.fork (leaf 65427317907527) (leaf 52232641372183)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118203876040775) (leaf 65427317907479)) (.fork (leaf 118205486719063) (.fork (leaf 65426780905495) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815667870933741150711365654) (leaf 53332690018391)) (.fork (leaf 4211031) (.fork (leaf 48934106603545) (leaf 53332287348809))))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))))) (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 52233044189211)))) (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 68725987057755))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057693)) (.fork (leaf 68725718556701) (.fork (leaf 70926889394269) (leaf 53332690034767)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 866625127531762202371785605150) (leaf 4211039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4325727)) (.fork (leaf 4391263) (.fork (leaf 53332690051105) (leaf 53332555735073)))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))) (.fork (leaf 124801482793059) (.fork (leaf 124802288099427) (leaf 124802288115811)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 57731139264581) (leaf 64328745918563)) (.fork (leaf 64328209031237) (.fork (leaf 881482221023039860632889884708) (leaf 4243813))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 56631493189671) (leaf 66528037642343))) (.fork (leaf 66527500755017) (.fork (leaf 66528037642341) (leaf 66527500738633)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 70926621089897)) (.fork (leaf 61030211084387) (.fork (leaf 67627415068771) (leaf 61030076801099)))) (.fork (.fork (leaf 67627146567723) (leaf 62129722712109)) (.fork (leaf 68726792478765) (.fork (leaf 62129722662957) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 62129856929871)) (.fork (leaf 62129856897103) (.fork (leaf 69826572574799) (leaf 62129856700463)))) (.fork (.fork (leaf 61030076637231) (.fork (leaf 61029808201775) (leaf 69826438094895))) (.fork (leaf 906244044492249402425136169038) (.fork (leaf 4211055) (leaf 4358511)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 65428660183123) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 68727597867123) (.fork (leaf 66528306159669) (leaf 68727329415221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 70926889590901) (leaf 66528440377399))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 926053502972486242928262037558) (leaf 4325751)))) (.fork (.fork (leaf 4358519) (.fork (leaf 66528306077785) (leaf 66528306077753))) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 137997233135739))))) (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875)))) (.fork (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (leaf 68727732084829) (.fork (leaf 68727329366109) (leaf 940910596906454227163330347068))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757)))) (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 69827243532351) (.fork (leaf 4235779) (leaf 70927023841401))))) (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849)))) (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785)))))) (.fork (.fork (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 80823031193603) (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4538757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))))) (.fork (.fork (.fork (leaf 4407687) (leaf 92918464454791)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 970605442699177659059233914888) (leaf 128106594902153))) (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 85221614641283)))))) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 88520417992841) (.fork (leaf 114909770817679) (leaf 88520417976457)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114909770817673) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 134704470073493)))))) (.fork (.fork (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4522391) (leaf 87421711769627)))) (.fork (.fork (leaf 86322065858587) (leaf 102814874558491)) (.fork (leaf 120407060602907) (.fork (leaf 87421577486363) (leaf 102815008776219))))) (.fork (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 103914654638235))) (.fork (leaf 121506840682651) (.fork (leaf 88521357615255) (leaf 88521357615247))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 87421577519247)) (.fork (leaf 105014032031887) (.fork (leaf 106113677910161) (leaf 106113677893777)))) (.fork (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936)) (.fork (leaf 1030033819615609698666218192928) (.fork (leaf 1030033818471898054197563752480) (leaf 4424097))))) (.fork (.fork (.fork (leaf 4489633) (leaf 4522401)) (.fork (leaf 4538785) (.fork (leaf 4571553) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))) (.fork (leaf 4571559) (.fork (leaf 101716168335497) (leaf 128105521160359))))) (.fork (.fork (.fork (leaf 128104447402121) (leaf 128104447385737)) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643)))) (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4571563)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))))) (.fork (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 96218744414351) (.fork (leaf 96218744217647) (leaf 105015105872015)))) (.fork (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 96218475782191))) (.fork (leaf 131404458745903) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782)))) (.fork (.fork (leaf 140203773124783) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4407731) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4555187) (leaf 4571571)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4522421) (leaf 106115288703145)) (.fork (leaf 136901614280873) (.fork (leaf 136902151184553) (leaf 1089462195056333739223231430712)))) (.fork (.fork (leaf 4473273) (.fork (leaf 102816351084699) (leaf 138001260109979))) (.fork (leaf 106115557187757) (.fork (leaf 103916399665325) (leaf 106115557138605)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 103915996946589)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551866543) (.fork (leaf 140200551768223) (leaf 141304358510783))))) (.fork (.fork (.fork (leaf 141300197744829) (leaf 106115691389089)) (.fork (leaf 106115557171361) (.fork (leaf 141300197728417) (leaf 141300197695649)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876)))) (.fork (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4473285))) (.fork (leaf 4587973) (.fork (leaf 127008023109831) (leaf 1124119076801860423673539772486))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 122609976598727)) (.fork (leaf 4587975) (.fork (leaf 114912455614601) (leaf 128106595147913)))) (.fork (.fork (leaf 114912455598217) (leaf 119311039013001)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 1134023805746833191920087416906) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4538827)))) (.fork (.fork (leaf 4587979) (.fork (leaf 112713566560397) (leaf 1138976170883411369896294056012))) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))))) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (.fork (leaf 4538829) (leaf 4587981))) (.fork (leaf 113813078204559) (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414))))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 132507191877839) (leaf 4407759)))) (.fork (.fork (leaf 4489679) (.fork (leaf 114912858317001) (leaf 132505178595533))) (.fork (leaf 114912858316945) (.fork (leaf 132505178595529) (leaf 132505178595473))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (.fork (leaf 120410953392339) (leaf 119311441764563)))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158778375661147563935220793428)) (.fork (leaf 4473301) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))))) (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)) (.fork (leaf 4407767) (.fork (leaf 122610379350171) (leaf 121510733373595)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 138003407790235))) (.fork (leaf 121510733455565) (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)))))) (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 122610245099727) (.fork (leaf 140202699612375) (leaf 140202699612367)))) (.fork (.fork (leaf 140202699579599) (leaf 4563499)) (.fork (leaf 129207986053219) (.fork (leaf 133606032564323) (leaf 127008828317795))))) (.fork (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 132506789404841)))) (.fork (.fork (leaf 128108608430249) (leaf 132506789388457)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 131407411962059) (leaf 138004481728715)))) (.fork (.fork (leaf 129207851638955) (.fork (leaf 132507057873069) (leaf 130307900154029))) (.fork (leaf 132507057823917) (.fork (leaf 132507057627309) (leaf 130307497500845)))))) (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452495)) (.fork (leaf 140203773255855) (.fork (leaf 141304358904047) (leaf 141303419363561))))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 134706483716275) (.fork (leaf 138005018599603) (leaf 134706483601589)))) (.fork (.fork (leaf 134705544077493) (leaf 1238016210762704572061983604852)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))))) (.fork (.fork (.fork (leaf 140204310421719) (leaf 4497955)) (.fork (leaf 140204713140347) (.fork (leaf 140204578857083) (leaf 140204578791643)))) (.fork (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331))) (.fork (leaf 4465183) (.fork (leaf 141304358756543) (leaf 140204310388927)))))) (.fork (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4432411)) (.fork (leaf 141304358904001) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1368103) (leaf 1400875)))) (.fork (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349))) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543))) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 99515533533201) (.fork (leaf 118207231483921) (leaf 137998441078801)))) (.fork (.fork (leaf 99517546799151) (.fork (leaf 138000454344751) (leaf 138000856997941))) (.fork (leaf 138003004481621) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 12885426187) (leaf 12886040640)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (leaf 131951059927056) (.fork (leaf 10201751576) (leaf 11678146606)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 13691412556) (leaf 13825630286)))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 105563317338136) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 113261375242286)))))) (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 13087703092) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 131953475846196) (leaf 105565330604086))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 131953610063926)))) (.fork (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 112163071557696))) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 116562057658446) (leaf 131955220676686)) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2236427)))) (.fork (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2531339))) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179)))))) (.fork (.fork (.fork (.fork (leaf 2695307) (leaf 2891787)) (.fork (leaf 3022859) (.fork (leaf 3088395) (leaf 3121163)))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3776523) (leaf 3776651)))) (.fork (.fork (leaf 3792907) (.fork (leaf 4071435) (leaf 4071563))) (.fork (leaf 18858770448) (.fork (leaf 20335165456) (leaf 20737818640))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543125008) (leaf 22079995920)) (.fork (leaf 23690608656) (.fork (leaf 24764350480) (leaf 25301221392)))) (.fork (.fork (leaf 28522446864) (leaf 28790882320)) (.fork (leaf 29327753232) (.fork (leaf 30133059600) (leaf 30938365968))))) (.fork (.fork (.fork (leaf 33354285072) (leaf 2236563)) (.fork (leaf 2629779) (.fork (leaf 2891923) (leaf 3022995)))) (.fork (.fork (leaf 3088531) (.fork (leaf 3481747) (leaf 3530899))) (.fork (leaf 3580051) (.fork (leaf 3678355) (leaf 3842195)))))) (.fork (.fork (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 18321965080) (.fork (leaf 20335231000) (leaf 20737884184)))) (.fork (.fork (leaf 21543190552) (.fork (leaf 22080061464) (leaf 22482714648))) (.fork (leaf 23690674200) (.fork (leaf 24764416024) (leaf 25301286936))))) (.fork (.fork (.fork (leaf 25569722392) (leaf 26911899672)) (.fork (leaf 28522512408) (.fork (leaf 28790947864) (leaf 28925165592)))) (.fork (.fork (leaf 29327818776) (.fork (leaf 30133125144) (leaf 30938431512))) (.fork (leaf 31072649240) (.fork (leaf 31609520152) (leaf 33354350616))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34293874712) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2301987) (leaf 2531363)))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2891811))))) (.fork (.fork (.fork (leaf 3022883) (leaf 3088419)) (.fork (leaf 3088547) (.fork (leaf 3121187) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (.fork (leaf 3481635) (leaf 3481763))) (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243)))))) (.fork (.fork (.fork (.fork (leaf 3678371) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 23690854446))))) (.fork (.fork (.fork (leaf 24764596270) (leaf 25301467182)) (.fork (leaf 26912079918) (.fork (leaf 28522692654) (leaf 29327999022)))) (.fork (.fork (leaf 30133305390) (.fork (leaf 30938611758) (leaf 31072829486))) (.fork (leaf 33354530862) (.fork (leaf 18322194484) (leaf 21543419956))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22080290868) (leaf 23690903604)) (.fork (leaf 24764645428) (.fork (leaf 25301516340) (leaf 25569951796)))) (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30938660916))))) (.fork (.fork (.fork (leaf 31609749556) (leaf 33354580020)) (.fork (leaf 18322210870) (.fork (leaf 21543436342) (leaf 22080307254)))) (.fork (.fork (leaf 22482960438) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (leaf 25301532726) (.fork (leaf 26912145462) (leaf 28522758198)))))) (.fork (.fork (.fork (.fork (leaf 28925411382) (leaf 30133370934)) (.fork (leaf 30938677302) (.fork (leaf 31072895030) (leaf 33354596406)))) (.fork (.fork (leaf 34294120502) (leaf 18322292800)) (.fork (leaf 18859163712) (.fork (leaf 21543518272) (leaf 22080389184))))) (.fork (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 26912227392) (leaf 28522840128)))) (.fork (.fork (leaf 28791275584) (.fork (leaf 28925493312) (leaf 29328146496))) (.fork (leaf 30133452864) (.fork (leaf 30938759232) (leaf 31072976960)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31609847872) (leaf 33354678336)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (leaf 2891843) (leaf 3022915)) (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099))) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3776579)))))) (.fork (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 18322391116) (leaf 18859262028)))) (.fork (.fork (leaf 19261915212) (leaf 20335657036)) (.fork (leaf 20738310220) (.fork (leaf 20872527948) (leaf 21543616588))))) (.fork (.fork (.fork (leaf 22080487500) (leaf 23691100236)) (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25570148428)))) (.fork (.fork (leaf 26912325708) (.fork (leaf 28522938444) (leaf 28925591628))) (.fork (leaf 29328244812) (.fork (leaf 30133551180) (leaf 31609946188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354776652) (leaf 34294300748)) (.fork (leaf 18322407502) (.fork (leaf 18859278414) (leaf 20335673422)))) (.fork (.fork (leaf 21543632974) (leaf 23691116622)) (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 26912342094))))) (.fork (.fork (.fork (leaf 28522954830) (leaf 29328261198)) (.fork (leaf 30133567566) (.fork (leaf 30938873934) (leaf 33354793038)))) (.fork (.fork (leaf 22080553044) (.fork (leaf 25301778516) (leaf 26912391252))) (.fork (leaf 28523003988) (.fork (leaf 30133616724) (leaf 30938923092)))))) (.fork (.fork (.fork (.fork (leaf 33354842196) (leaf 26912407638)) (.fork (leaf 28523020374) (.fork (leaf 30938939478) (leaf 33354858582)))) (.fork (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 20738605168))) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 23691395184))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26912620656) (.fork (leaf 28523233392) (leaf 28925886576)))) (.fork (.fork (leaf 29328539760) (.fork (leaf 30133846128) (leaf 30939152496))) (.fork (leaf 31073370224) (.fork (leaf 31610241136) (leaf 33355071600))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,35421459800942293848067,256322381096642822933975044,290172600616895098206425094,281815159004980933183323050757386932231,43893531317140859200334999466348553,290172304045878823540396042,29856974738307892275596510602104844,329669314667782341886561420658827857942,29856945013238511299420266272559131,249914984625692740376979467474434691100,297767842154853557047076814216054706231,186104251986542214890497141950568992835,186104251986539797038821883895200616516,186104982787173698806800374975771217992,204715715923834479875035254791665913931,252573765106094788093570493781053444173,22717804197570936019325552790081617,2795589178279578608743152335584827031729545696354209435733,43567507215594198805125342282715223,252573765135816230549585931142220648536,42512821916204311943080085215842393,180786690887057399296261342489443831904,252573765106100831984798803976665862247,3763488851832612090560235606133,19180040270022906191279623248289334568771031161,180786690887057399296261375476134842529,4536095224758256227553485590690,32886730854116157514563312765433374896712696565926,4496476306026850073976747790516,29856974738307891843248747082846392,329669314529127012267222960764056244410,2177945403340812686520137377560824216293600,22717804196366732980586534314741988,2308629783299049774904388932634775343337703,204715716399240931661029344854877540700,13738239170499473369203402596375472641592136029,43567269502090665129625028923593055,252573765581478272060221599536183152993,180786691055417244786286724495748370787,281811264752620426047860531181550571876,281811994919366157507995793282596868453,34400878286054996355003299541553510,139864740199,140940972392,145237709161,143085244778,110339658092,3644650234838908657026756776301,281815159004971260743622292214492959087,3644650234838908665822849798512,252573765135816230549585931148931764594,24989711405599679413259709092335988,35569088025425112076662,2951377208353343733151826252154,149531234683,129667010940,139865002365,212692057414605377573633345066795798911,3347527697054309484932488565120,129667797378,146311647619,1287211731688800043706501192404475069912759643485245831,15578396065443909484708332898619785,1050914916353882458183029599940074906718607,1484759985806680735895459857299617038740705919328588177,3723878398533872701730916635028,30506011848043778176203174583112086,2991094064391856910206391095704,28337441763843861025178,1393966071032206892330924618769496099525020,212692057929625910616795628322530791842,329668097554835392535778668967513035215,233962301564954213651349200758264304080,2206991148294064896001969964121238533673771585601999573479,329669314667782341886561352488838500844,212692057483959033993285395959386706413,3169281252668872079474821173742,25962752021863400093065534578921969,25962752094399687139706233443357170,249914984595977343288003923809345999348,212692057335377215059369014069516308982,265862476112590165051119559366939251192,230704291090012608400501506747843723274258610206158836639142490833431109407225,25962722379003041012121119165551100,212692057483930019773614647058216292861,265862476172014914599720371987679810046,43162096766047774152942870219264511]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 53134590836023389405675578296654734678368505041097421271885419802297915367589706286949646841140903408624324826278967929571840284378873223704612153784178543155242189717924054850891079626071956084590126100277197472054175831917989029869869735547332065323208938718143384862533467254074549093981152084115835424973458332271765154381628186741346506271461046726666091410847792869177822695002509537127930758521577665580934793789156989492751165210979983027404737386180407184876364775417583024788929004543374629207224226764850787787647445611881324154677961593384884244273479183950651184109400364530894513682666529144340924772025035679372691420711946448265538722968736001063900403178418865173069273696658894914191369123366188115973255540267543024795751469528106422845338305987008978394888522428269363240145620735493599718632745139561033943494855899699678147120254967675710745443462519780401704999063935103406054479806513521256450395238078762198929931646109373647580803562538378646535560442692053850082881126620706123119153902063209870120585027851141701745467744543315326784561834877517286691045265252809414332216234646049674035191114961589275226013328533720357958285964821825435162834226520926920969193836175659463131151858972476110951075274113460922445218602034597043795266400326230104607402210083567560113977627086658898895010850909029905202102547377648612766969100057245771035256706134840163219408172820882318378036817568219835319338230306797636666633831720286778563626605454277650143210658372090601942626509413606724395514420394676589378273896978050641293084391376176785997970192159856194957488623743644428797763315926642938212906062656733480862260811386004401836806869995109096750677817067777120859705910982981520196079250147093072578437128818337246903942025563027489231053613035807976263301080663371472508900298142187685322303269547084862128050269053260344961247527843903185192574830674091070538846119832439672867891607551434929515838565221354644793575668372269897401781358088793712280845387870134102090608116983063481223933100532193828227744776913876630027163094888006554937735213263104717275756964182472709942368317120322207761058937362128138944714581223285790588801288525738022478781708224407259356817393203038037962770792647614994614323272787310165325941442753479113652758470685872502022242283572619584495183570821624701631951642643334894427585096144336365504229383497823819921603250392528660745015238163075362263781607019211905825448578640163154202780017042090973309652076874889977312670718353310168944002885585986952474573388664236119900318489485198363645556628456880938220593775761723191839164330558381366730765812435490644864457421232319958152150674269191149852886645133418467647034522536325755972705066191308080839887720309058706078136896633583031277121621220016106270762566982781920548282431627607061500656915884475702077124943047423983645049724219039391430872282283376389476810199607267372162634141055640535750807761425358664156861745480657807112976658351208454293125299698176291918347261684387513618585577479348522919073028084127668894589117220400519866687409927263543334555755284007911670763863709547748654080911483611080703746705582006772347903393109291286055006394501689884739347438454699804630144934751273232412021762303464474897002982277326)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [186104251986539797038821883895201075712,2341300877964058310528334680080217579885057,43242750948432238402841872903016963,144701559300,285803329997958015855437189731939979782,244588337056227926256283004403328782856,30830530399284353119650688324735497,252567355894381476621443718037472711179,1927442412807777112175977978291178477523468,281816538773338266188432059822844940813,14485701096052425356112877284192454350144731044892784258180283439789011499345428299740479479714319,13684705948629901569421291598759607154434653377621787979214761079393049686225532070070849869287952,12883710810158103257203072244309259746354962031931098132392680867737862625037915928313603075183121,285803329829594543882776625237187826195,29856945013238511299349896722158100,25962722349988821341376621411570199,2572460977348486104024838683130305644558482830987251360878518244654982666796304437172065130104416843857713157947095355929,265862395022569459364472591800288678428,329669314667782341886507307093751009823,32454242362093741088905258800255522,2341300877963929563555027474510490168103459,25962752089568706389893164498194981,38332655688352675795925239965804248288665488287348798308761075784609709058906375670394466150649079455074979254823,4912455596463784758257670165033,25962682735907564155164629111149099,37321971159045143031472553543995949,29856945013238511299404873109770798,297767761025218769955777781656116531761,4679238939051051430736856220586707949330636646629762889737605337763540511274165233407210603444442032144224819,2341300881777161219535163002771723456516660,149533594165,36348603640774365979220955191317047,51428270719520867713969500001918527113850881878931659873849919,170160738060616469287952356139521020483,1481023850744702943302068360190755915174468,904032306555553959086944797447808493758212629883982407,3961659608259324773984574607946,285803329997958016003047179914728378955,42594189297145527381072347183256141,35374632025900666463176820036080207,4575714140242945341170752361040,4912455596463820795857493037649,329669314529129430118844100839923421779,10348640242513888695765120031128780664122118741,18590801171759284883602270865481031802559063177602779752094932663637855954858064897906204901216854,291386100670714598491165271,44542568424457712653901311507501657,154871207812487934389456438956676354655,160191122265759653997735013575931204195,4219182569978255863180027040356,40242836263157024156124961383420518,212692057454248473050364196373801210472,41945152189828673927506035142103659,308311653630080067805385324,2177967334304510441283648871111916238934637,38133366589275718217158620500136559,10544766670265815057580245487241964792448763014180277588593,201928716285268352782980632197873793597228575969432276123377228017703304635395949922980466,204715715923870748239973569215937516148,30830976061325863755319076650914504,3268289863133308068728265839309,543061503232797554718987713402705813088861971894065009575973917400,40242687689799242288995239051301595,291381968221724325689692892,6253303244507675187566603638521998049556854660722368189149,4912454387537965143628763894496,30506011848044368562085525836174049,200727545010060170946699873308924908258,18323802792269171123302893152209837788233725112308198155851552462660078489135484829153334640349928,305741993383089884747231710163694392042,159519692467025821451359720850674422509,170155869668251019964563625116552663800,6253303221486749609255101075570689124501546654527303979816,255129184913510635461812824749352237511577125705032173772850664874736857158474,11280364530980378038400388012060403033425221266563219854187,30830530399284353119650679734309741,571196158951383945761024832526795465228511169911665283774601287285785233102553380125285083576176593703792,2911758290802529200292499755889,233962301564954213651421278145123488639,233962302485982816232872466982086415325,3941850149484205748954369037278,38934121151476961210107659141483090616772921087157701752547380977000031580692704337811313252442405822525845115871,4476666848432088471460024292329,217629081023492809168786414,991003284187284262610245528596735855432689,15578693200077297527596327524635642,3704068939758483449699226031099,318948320472903745722686299295450593217164907318056558150485358523684135703107701360040420108513700683463135489790972,249905249039370008780885810517409272831]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 498420891089432215770489614611364402220213509126660643690953032037782167705760202059993787350066208361836127435091952318382247858285298481435671386478706820626597423214892827427965980251644088500114288306165101779529307464007679047167283956014698212289056109190764284555562617010313882310645010236140256215261737127269822179983281256780849025674865072665321290454451428726763855440046318590846014689393036793404026081741817447697663383932116525703523345153849432938991389546635827801317785336196303065649343745766356360579111061636391205647176787552017049006426608831965359636197427442184337774922450214731037559237622567250681437717013718922791405857393257676989621854068533155927861871289969246479608939879905848913809927182174083494507851703740306716505709188084070692640415206683443776154818008899401059318688530503836136143200327026130554576958496248264519742590815416390617769761344674597280996994813543869544954101161922693643839588753982582440548370437428052632835033334262907867210285867328115541657808593733005561333853119162976631069386055955914173830321633719409597457633045911795360160409990014124077637819597272791481122588257441772563094443704916826191090780732510024006848562188494031441693164798996317801538701658307379357956328864684184814613761908768889414051245909004853949641228441417463239286751730624894408078507196836488638653852172227756641432475466873179297995834455175290058286137944394218967913238130995679922962052945657231003099274945144425175948628531699003209975043494338953044504582430583140964543631213823483621698015252670661688039953452444832902345393567900953948621279825175584113696691872761135541708125419877590552392482109326073317471750018526980710324315785784985115716349074270889732566102553380686677677572371434047776762398176131446952770465735801158343385119121758026350417257649136288132850953361949449777159789480071429801540552911756439821317219696038517526491716901778292540704459429833300957254575074849170210224542475126772416987908764224926662379915094462502501077018001111926230959424581058690244375993691793441582255110802634035101224430172555214857542288281474440996685397069757277032675491150972896405445997155674640391467166943210457047725872046663603855309848050235529743478613950892039313891353608216240039396519361508196729374719644834979580677651304867971494644550022229663435742600703219359247240775751045536221324038312364489201843184673931987432544927501070958929458601613747710165222416073780991373696434542268950488330013315794633312682482984578309871205544183209763109923290393214438757366083868801880155665913473969092252198493629429256649461393923020053518587526842745337868139152614431185718637383810468403001797458117446221035489353346090703147323594230088087309361301217043777096848566147540205793847680461978148082371632524724203690466679979103579752516662661035110854957746348051680129675543631285840850546113173880448182610490314338250833843830308211184998460806069345999460505704325033889246883814280697137003154388663195435198289672248721114288369863317568495201297787916466558447616688668320655255487279334262353795913978555858338786267705194677634066476631851022294001144875319553957666)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [10750097204917298739114990341464076493489706016,1383005856507937219655295756560047774142849795557299273,316485694902111121457594670196794573135378523098847846739843222373779794786593904781292537531542371795725762565346413,1904778989944496737362874782211160702384589746831653498132118031741214795988735101,93547479481496098222068212631903305031098204689575,156866754083247740392089544685880349963,2674044785497858175912212894988,24502874109260193320881697697502478,265862475864968302991017218532130723095,24502874146735860711267074377717021,5556157812406466560071081202975,4912455596463784758249346536736,580163615218890588182516836162575640710583316555663457552320642499970765461393369810587720466132803622177,4679252379159942524849112111952605570619896949203243844362929558819662639408685520421338749454646901601309996,6277679480876034028726740227151994090091899870011596739930,4752700335873719241063092577746339107493492349596654643192901955603276433765524600424504067466413582474909181,200734117808355358642840545602935657983]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 163264516018734733324910513096397545266044833373877484622587286392333653389002612190486545939403719782595626043873479655544599137566373130285523877542123123749324313421517395979624670442514854074689167812853222228069314632312846052374400085322109989715368114784409793225818896197385045853023488553579104857368472581259976494552137622656587307044023816747455138052620427559078971390928549278562388707505414293851189349337902537936771129415393439741437906733686003727686560620882477596023422298362167588965758423579289974891635354870115351936660085724651515706168766579804792103616812161606783969890460092202376762995321284823956789228100112367091036006393992321954500994730936106602061179241306404252876458603106209100185701160539371149508895747677940801182100229038498950287800098175007469816031153471660428269282915957217374080525221959796751704313302896353071592956799346604423547312046528150978305142210069364236050103229413957167890847804986677665619670705124982118016769092289653854497280447236661976806243714225843190592260121920682913106063714689246222251369252098953683321508995119778657100101557908223281957479442881161972739285558024617254197685512257264403434745327025834010579900314729782430761420058760156337241029030677946077390208768147597699427449077634449847880617101964989710033798025640212371990132589101099089563596317874205610003729260501012926192236363856349408785488178659659966064326668128911333131087605457986069289061052581078049639084629186764384399571558929446693576968738966098645851796563638826982504979623561871673143552694053936439840555080523852933609164300476496593132400545359825338836294028141521874939946619509933085070913398526890054866947209880480911159598765829878770066911825125859973532805511646734337867739850894522289987460359048182593964395026900400029445753425210484087076919458350818746062456261442324887089144675697670351026375080346374552157772139178108966269431622307771806171984132038834237402700213269072912183143884627378500070731605612364790073684804489439842291496106859783063421593735273625877754917841596635266348654654197534716471042677740899850203475560558930147516881328383466000065512193695996280970397714408469467598192599592015488353889637360509881232578519609685539421090512337135935415971615660217541651006275121534502323879919701582000078326281941333221952235510277559545487609652085134601843543680414346244564940141003736940047351592519329411237201604039516892392219293506840626619402063831390708245334220842800454576270258412776450078540863121623485866617919845560407731370309140020536278883191429447697245671445048888958340612280097996601729626862397067875553993560365844385197335300870887587876387052028832240343669418853568590501547249792953546204414852547815386860307572669302998743409453381635206901744842280754878997583383861061319593752003501621254356684030984420584190394418)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [265862476152207873676006382410477868634,40242836263157024156072184019195492,571196158951383945761024832531319366750387759580955309511860116736417003469001395309539518943860078253671,4679247899671058988939278610480447201927242287168624038296124978875502594395951309128424057718053877227558509,252567355894381476621533790031094126209,522114914574412907308540571340787107727500666436935006811827263894373253364747979945105964587402566296689116516030084,265862475865002157194043504385235359366,25962752089563983933327306921514653,38332325361829276280930893311678772227025981836723436221906362864095887769512479019087418973973647903521920620202,1644360053834124834132871930343372253206346,30506011845625926320801136804271947,1039013189662957908798538079091496591979752074289403003869142856604466994026087758153082050387,17841728735527874296977162124257494840061204308,571203542291069005471864835279052261190305224488870886876039855358541407661072808838110645412663195178847,32453915510862602248077773164025697,34401264537855543892709526683785060,42837340469862738669863241236420458,43486615319706200879726026239842157,18290427994834363934585557152687703901546735003953320514413069546259710969940038256057861869246322,18423927184579420814735246009323300908709404036600611312534759646748599702801328290434296999679859,44461359499843887198057040104986486,45110475893359959425771834543511417,45434994447018386152554990564087674,138791065467,138791327612,138792376189,138790016895,138790803328,138791589761,138791851906,138791982979,138792114052,138792245125,138792638342,138793162631,41944676733798531495709248820713352,41944914447302065171209562179835785,5120248157181329974775091894154,139867363211,139863955340,139865528205,139866052494,42269195287456958222492404841289616,145237448593,145239021458,145236662164,145236924309,145237841814,145238628247,145238759320,18056804412779057363003515438938643773908387047013616559608172261682301023412904760400464379484057,18056804412780514394323601653575409139012064196820561617700111870404155687432780695899100390987674,43893452030941640426186517068978075,146312435614,146312959903,146313746336,18190303602524114243153204295574240781071056079660907357729862362171189756274194794776899509917601,44217970584600067152969673089554338,140937697187,140937828260,140939401125,42593713841115384949275560861865894,142011307943,142013142952,142014453673,42918232394773811676058716882442154,143087671211,143085311916,143086884781,143085049774,143084984239,143085180848,143086753713,143086819250,143087278003,43242988661935772078342186262140852,144159774645,144159053750,144159971255,144158791608,144158726074,144158988219,144160364476,147384932285,147385391038,147386439615,147384997824,147385915329,147387488194,147385522116,147387094981,148457953222,148461098951,148458739656,148459919306,18457301982014228003452582008845434795396394144955488953973242563148967221996774863529769770784716,44867007691916920606535985130706893,149531695054,149532219343,149533661137,150606157778,150607009747,150605436884,150606223317,150605961174,150606551001,18724300361504341763751959722116628809721732210250070550216622764126744687719354932282640031651802,18724300361505798795072045936753394174825409360057015608308562372848599351739230867781276043155419,43567923175537542188611362084788188,41945350216704183943947613135673309,135594074983953723946954522840694986718,42269611266746657269405941041076191,42270799756893072633023721590888416,44217594224227918884573400583509985,44542112777886345611356556604086242,44866631331544772338139712624662499,45191149885203199064922868645238756,45515668438861625791706024665815013,43893095480028267547037878207059942,43812342201985809133755960339601383,45110416416619516040888584421906408,44217990394058842542234905365321705,44867027501375695995801217406474218,45516064608692549449367529447626731,156864157617870763629943417648714356716,156864482255270293048355539223127791597,156864157617870763629943435240900663278,45435014256477161523720047385778159,25963197756440607443559670334101488,40242836246231619887554211526121457,14485701096052607762931503305599217520302931674003862925628689641602461173942485197886066736076786,37159692081219635016118158491752435,30830976061325863755319075576125428,3644646608061341711345616721909,3644646609242095408873055229942,37322020676646271670718814619047927,32291636424574613711617968346077176,3169281252668872081673844430841,4437086614293784211702045218810,4437010451524426632295009490939,4437086614293820249297304688636,30830500683885788332523516058834941,30830500677841897104213320446416894,3723878398533908730527935633407]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 261917854715514632382460805869222364934836078121894324909000869674176906009225534747945852617750671059241761117847030565657950945792576137741438033284660653612510493648156448347620414718278087529686292956714387936410834124456991651359121505371699759258207094173339381215194483005440384048690059481268057387994594108376690168287505003598656759748131375912846796722161895039372458998480742131017058069257797588828180731821675510542556381987229573128456856252787816870757425867818324853345572155368485688680057003054262056195616122287623225992879558432990749424030409511190642182592067150466727142199101109687877044446446074253278371114028323355081872694344611544224873097565392151640830835463745850906494804285474751749293148480728899811712381261410242066879608277376924910282619032762004338121278021741415390897539886229395559388156977769184916546762846945689101599768261375777429341237695718074833596484211131539242002847653846406753184049366088820002759254825225184701435906197004886926420097267519535535913689134821102035773000271412745552689348211702007051426730024077623407924495825655135242069849752689657350844406227587966897900742400640308864240251338303522711282702643737037957983563112564193296017328930502872496661866915512350489114240740318969042193407120264787305094546031611290667128706070339129719542744202466271603861013992183065151675100502510262189460740205928908179381463930958946591428676280667561316960705291653074973983303928421507784456738898974427041642565273193934729336486865832146083936418774324324591336554934148822181737997400412626287477925643739505484313853339172393626037270501822988639627262826771802718316957010390012714561332776413112734549882572876905402834312451012596028086664971863293081382258817914053768888505749107583569915129448346072562670373158646444351390116795099554802670191596283510873066941494446025165855119601651963180587940589047350612415487432026320762849349267432010118324519829697326242437213096360848290361455351171498130448966630663117385111033278187893474994153928022827583249358527070561599639783682058007082234229501810489321455503150129952247556732338262157505201549152308596776754561780381549641329976957364524648485718097074700827070189087268735932618973788271370231626460517287318123102148246918496452005980399701212937489284119286814025750949029752370181945523034799715331368884854184400453344143188508331497140049815200595795940820630379547163507587829385025350480160596655668505220979270918482066370441563793343274320241759178598909401322506029660341158167560007598801071615354008226783004538937723857559812425053813249344545467909652542765560841868560273986468534047068580017807636039455994000913612700480720870008844839777444407725165944889442999787432213494531630007798430078221643341635945302221467245508449697171165150009551933218736521296161132211348237889496415813406032781529692506036301036377664222099584881878157572936347395228566444941226494442710067216357411752410032307390253228691133709319665184275498143148547131640745997901831430009163640131656867270042167386196537201208365792668538326978527730008452172914453558782576076129988927862572574458431230440777432451671709786716376398058076754155627374480861404635753233905767941242833443856740498941189975622468083962666819957841829740523695849136141104656910927692404504033108024604266188446409282847580024548491727976987603106420757400632726772375832750486786707704681030713103136103421291849474312624016761409027910581557718876361078753703601588495157008237161983722378221621802441246525474)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3723878398533872701730916669440,3723878398533908756916214700033,4952064843050818288247934425090,3723869935610413541557664487427,3763492480381300689683561191428,3723878398533908756920510715909,3644650234838872628229737814022,3624840776211147409582807521287,2674044787859293618926168250376,216680227991626147812073671582868936713,4912455596463784758257938601994,3307908778618033211142551574539,3307908780684086572792720857100,2753282622960706511864854681613,3466384448673483194015612344334,2733473164185317259833700915215,4357848780225334956892925728784,3723878398533908756920509667345,3248480404358026903089242707986,3248480404358026903088705837075,3347527697054273456135469602836,4714380351965818014969986160661,5051104882929962842485103204374,215350837716757361802056450171237144599,4575714142308998702820921645080,4575714142308998702819847903257,4575714142308980677426222143514,4912455596463820795851050588187,4912437462133768681051288770588,4120135278462438790265752262685,4120135278462438794664872777758,4833217762395335503453115127839,280485769175771770241790212776003835936,4120135273887592216790255015969,4120135278462438794663798773794,4437086614293820240499064182819,4437086614293820249297305212964,4437086614293820249295157205029,3169281252668908119269104424998,3644650234838908665829293299751,3644650234838908665829292251176,3307908780684086572791647115305,3149471793893482829642153793578,3248480404358026903089244674091,3248461060364195340917863094316,3248480403177309174984658393133,3248480404357900795702069696558,4496476307207441694694159095855,25962603507745050016945417319618608,40242687689799242252902669551704113,281816538773338265745710202053815703602,3169272794910591342927906904115,40242836263157023597555461481076789,4437085405367964597072870512694,25962722379003041012127721604519991,40242836263157024156124960578115640,30507200268063640538086415674382393,2341313509524280540927540774751361975097402,4679247900491678557192498836622688680197520157466620674439461829090034861658922643820017984863395910518937659,170161873905298692911489821609418299452,4679238935770175327262071937460787625369382548428153737596227768792156571227130442080209482965595817003554877,181245115454917082018488752111769658049384592709694,1287202962678927056298359362745851655836206944544626751,168823957093254055133703095283208956804547094124608,265862475865004575045682733644121643074,4679261338139712328996575195886646900952144966953770307400528775903310006236239899307322832176693834019870788,26611551472501989533895802172479557,26611551472501989515868194491078726,2896563935180329289225474785376220488997062,265862476172014914599450145013847562504,30506011845625926320801142173079849,220046932590541312071833903,353584789282056866021444330250694629681,8578361954309567507526307576916199206793465099662723182322458099267883816697567891203695686293811,2373932095302306522208932002361829561604405,372202987712335879953086845153663129912,285803330275256584802972368094839118137,10544766670267242386942714080437423178983288814222006819130,10544766670267242479508822560052658957732427532658234890555,5528158148070635024542851524516285080792810090440500530231067078678118404553700686919417667902628363324553684884406769981,30830976061325863755319075576912194,1263261749083912920786357703147558789716292,252563705030931376126233574522846288198,18056804412779482410760156424512381813559696954450909611748900140827928396230317565338035121396040,81323718504464987008116628326194256174044408110221607732788996448351786912022110330363740697528798296948961548620,149835186133683109777150408754890643122745770816655350321984857430501520731334675032982786495152757070,233962301564917944548451073376853662036,2572472059162728839972117136549222730416975083466518110058658196298897027686965900524892133741397464173844478654173780412,2232718262727350529591817858544473630947029868776966307553023958802194581296821473456267827647,571203541723575226896610870619945458351963922478168451356284973544158974632786797665717070279469026089408,70273941129705471541184361939742890081443231109453630501014515993661068719318049401847002046769764802,2814898823222011153470953464510555282020803,30830530399283615249872336041449925,305740289611161949215212099532488088007,8578361954309567507526307576916199206793465099662723449942303474514255430980014949820943843826123,372203474579307724337596985681841822157,8578361954310599861632580438566048026479160962062382432510458845423002332281467728281030287792591,575684125734547222865382293010374307727365169295429419909565144095425841410721021444758867560601531554264,4716004358017410849713211744340981805442603609958323383062227474555943444399326068732828313880683060909939185,28446272203770262190097397785272583705655870409154703557494906299144433229633520778456543791570567366516251391272765838224437383010349833728343047080833882874713330455110851071]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 66903676400595847836033181578250070077642001340906786767100577968003402837994341371333416987605750666597889136539922981490374488571348710769067121594164967095658155663107251625932152141872931112884811483710568133323485192312645670239352235749444021207746501527259060735306861202550465207787184956127978602276168916885605959588377653715499345710009955552322952688237798773816213801424936894352683026616732800050082400073602034782289628840566410232033737368728422938775716532924534312036643485087444268679823245182652867656231245143458353897423882248349098908123789331996567095620638218058186503736401090902145624833783463009408029591102780845596930478784818643732695565627278913180367398268904975080928631030524393707373925542473412802194335350523352668391548562865877517252127051006686608512890393665428046110940367237483912053421351570917924775366498660687707522724119485325530788544778488135637149736372176636633410242567173064715513519710067990637674681462347353365611571516220475055088474714351397257959802011324624023664267557131722324689127962041396916250066785119230619457079626017713394707678774715966494522780434446602627781483349014181694149084004341983536203996732719870868797949346513272462950100882671968264035825156550041604431101624921999366807348688038729255023792765657776984269097262081425216870449177323126651374174832738686034905223074519320270434979185984453686329067074819156743715372215568064342993723630171465413483344260751695041561775549586035860811259815552985344210827923257561878841738261350229064426053241458168488562538747247180973931998753681706838434320213844909430666636080445198475453179614550665157360858946180132884525413037699915924025779131843524211711838550658364480488479126294717648372269949829192686851974593899912470967835884888126720963425387723886985600222035529172182880382425475961244640107909445358187852559575686436248354417609495068292218673207557187962802614784037454679207819669580490429641462649910220348327434931595964124817870099822278208450634166918373920137109587198364773416350944237637735118968483084943583753558859050608851298274100979180752892315278854666661301789904477326833309166762897141043403496274773484606811334307010102558804471635365669624977150270003885297731444469975056142544507127247283666484541381496742584067890418057647941198893098896239386718182881491423476147462963069285725597711194358739767140475493041744179626919733117271640455154218142350237652196377363136405877352002224930220678911356895883108210499541376994323369130484844764568992449359075567446529200352575586810348831846984555761508164380342578605683235262759204241144540388553007595866128705145417455090000929532380071347935345215175478844396149494491085315226575561764923038207189348772347930913597772377233977376823908999971722302165434451357178040331807487950383241947078547649766407395968751754572695180086590955079398777369232714907840649548331187919655892904012000512795064142100097168131174386453267601302267670971094527802835427668255158724475255331157628583945272790306169599664347157589100655287601975455412790208670590357172151099358506209194915710467122029011693002164990428721459664839421995620331897600402125358954)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [244591987919657472651178308204752181876,1341079759840499971006083916684386130050996685400185462,157122042436485520159703673733862617460938336803457,25962752094399687247816819930995330,2341268975356205881830385713793776831863427,297767842768886324380384625457659943556,25962752094407951443202838046874245,329669314667782341296265610299314707078,3961659608259324773984574413447,1677031144686099795064038543006562897468041,25962752094399687139712835882326667,28559851380101300345954324523784846,571197800190422671490370130853589547194811639307036602095084174660603349537193056692057952814284998285967,18724300361504341763751959722116628809721903861725095819830179233566126278000606081860293902834323,28559851265248772599960081387231894,204715715834672574343773432228915321495,265862475865002155865607695309296114328,204715715923870747649659740058528389786,233962301564917945138945061923259390619,34238985495089327422093531833014941,18457301982014228003452582008845434795396565796430514223586799032588348812278026013107423641967263,285803329859305104825625751834766809760,1341090720299871455868478214488672755377476238050761380,233962301564951795799709984695933475493,233962301564951795799655930503409703590,13787312393393289934270815238128820691041227155746953042071006732523158435893734544402013343231413085137458142618502347257881896119687275336509266602,6154876281482826839552003768441090460240063201800580569773,32453905642403350847595833979312814,265862476172013705378482625205320030895,751327671079381300143742187551609514912241527158020785,7780118503785325695701548030090137207100434784250936693388508206898516998004662453979268031836550556962364084,36348613619248819002193903611189942,281815159173344405303593612030386641591,36348613619248819020208301852236472,36348613619248819020188510105639609,269408099156990343750078204944663368059641247310125754,200728924837970407901520284693912001215,4575714142308980684023291910850,41378651200962255191273814338542276,3248595254672217664877706353351,3724019843887875353464639560392,30506011845625926320820933382347466,212690516020829156466243086382749719244,233962301564917944548577176378059791087,5051104882929818621716259117808,30506011840789484884347094132562673,10544766676478624438165159962418319496776630366195948198645,1677031148742631301095789977472634523884279,29856974723799896564157659196332793,34401432955729326045929113350576893,180786690877146625427060645501893614337,27098388734991847698855393933859587,4912455596463820727671933410056,5716005690453829319751669583890992020991286702870328944601574228400906,3248480403915305045320213469964,233962301564917945138872986736766786317,348928272010818129802198241841128774415,1039013189845394374722643260413051693440324952292600199784577971353578014322248970295878720310,40242836263157024156074383580240695,5716005690454001102929915392217054021620731186371920858858255186172730,26611393006504373730557868005104443,3248480404358008888690196355901,88431287059663199562113333663126607758584455469886,5476929649892202222477537254207,44866938387828230500183356050053952,5358087406120805716087221328705,14117795160804815050362431677700930,397739251164516792961964869,2814859607507293618933214021940750292458313,446096283949101959950211916,8438462950027488275032746026441550,233962301535207383458027994200604154704,52093929536524157819732,244591987919657471765212080543328803669,18057399242702988613730553352900496000420507167873684944122748636149069360574510284874584456010582,138253991962742876746046859520825105240,4679261338960131648465178200959081138261670239140130469404689685371942060624638135614451650315024690592193369,19148843016445345784024781799431004,314018409584281299522325112045041007251395026617484319930814023347695442348015476304290836837176772622750064383728477,244588336937369965121498335071832546143,29856945013238511299404877673175905,26449272401930184010181749831211874,236968727547448260767086522290024252662352056466834517009813838695,289791500574969112473386972039515609962,446104400660633770826767211,29938074632308680851132003371260783,18323802792269171123302893152209837788233725112307832512822386987646264754243915671171102327020400,18423927193531785727347324576349329231601668137098941470218547606024678793350541211990903083866993,180791640716103037802978328794078911347,26611551483382321910427464744835956,233962301564917944400877120798183136117,2015838965483185568033564449499937298326956250369031940229898281883492889244310391,269408099157023010857464874322448136472502234062625659,285803329829580036330057194135986019197,36347989618887069809970807240137599,30505982130228099601562316544187267,82526172306845189854541851577533831527889785876202515996314787254918779157572350621828615235419333290896478280583,289786957275600186021736869247859727241,12163081962518817783149456122192284835645991449880456338317,204715715923878005484186006542571314062,200727545634048443732645679314963471248,3644650234838908665820970752914,41378651200962255659665772335012755,38332820838170985018496509629368248283472779865006119720437059583931793195467508662166268823806279128298834467733,29856945013238510993142506262535064,35374939035030409237454178627525531,10794834846150292915268020629002363708123716508,19914371984280752450276400072592597764486571597561891083544396689228626163215282314144,30506011845625926320801133582130082,329669314667782341296247521126498343844,303295786343373907193575950231438668227176918466903945623825850379556793026949534460267491748295208593690496227083049040573733803,904032306555553959085484315401121974477038676600953773,5138008103359584007849602789076565802549090678251856530366551362693049090405900827145024954785394492354698159,2955855452973851280429864130563700547566652550972967491189056972268637910266905894588461428999130457740423982461074949548112806517684,354244615769565360657607717522465987510,2955855452973851280429864130563700547566652550972967491189056972268637910266905894588461428999130457740423982461074949563506506177464,42090562382721712192303946048115227054482150836239208696762788764277584376605310606618485427948591736287611952057,36348613544293647100473243922865083,3723869935610413561348873788356,1287202962679106736687261877917840783126101621098421189,42090562382721712192303946048115227054482150836239208696762788763912208967272585688413475639552269902233972349895,353584464694173729691511836379152718793,3763488853013491957046961413066,11240925983341441521007394059237973753093757900,353584464743682867896637870471059151821,1377018814961397298710094143134070100016189727008234446,3723878398533908730527935536080,27098388727737259745465289083919314,3644650234838872628229469379540,40242836263157024156127160138374103,252563705030939839788697532302248221656,25962752089563983933305310782462937,186104252313394660267135303733100157915,40242836246231619959664587495087068,40242836263157024156133766066609117,269408099157033899893044085076450046244453651451059167,42090562382721712192303946048115227054482150836239208696762788764277584376604645992620592970012103803960452815842,24503042582760059558288850816506851,42090562382721712192303946048115227054482150836239208696762788764277584376597999446914242109732944116026225826788,329669233399483758267625721757064141799,329669314667782341296247591502758714344,40242836263157023633650230003932137,4437086614293820233901189405674,354245183993957794326849152608494525420,180789044280397931634582743388680100846,42090562382721712192303946048115227054482150836239208696762788763912208967271920912156306352402454607125821889521,372202663164052316589805480618274986995,249905248999747460172139049569671027700,22717804256813466701143979221195765,22124680539817591831485038769703506774580435958,25962752079892577412450068075027447,37321971167507476194809173950995449,348267877318712142683245419468543040507,289786957275600183955413245449687636989,11280538133259982205459231384879482356524236259778277809150,40242836246227044608564803598195711]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 23260330967054089972659620429953852779779281157456955595428171642506002921995409988651353582223803766968142716211329681674071509199495388751166301420537989529320721103085522728499910101464948956543967786259596431787279960336340480352229531768405034993726659140218862718273960594438313290873244454292757232472250974717954981820798044612259353025567207584709673958842064715042868773470311446411018327433854098331925931398499398365433547374644936515083365477351840550506090913309352776485644053776283972967710981862186579175576584613817517037216976900508872890866745321294007766814980465196955957170902828113037398416864754573151547883061715684078330998708248399975467803892170801251920226518896230472315711070042930596276489845978925525613260139008158022644880117612198320789230186203110334849587315462654789471518823054334558712301168689859686076828227547927851204488603049769866672971637319190623733639461867008414571196656639899401548816779115232787529174772169368115584766623670617563427383782914766749475039401008159147303864828712949594801490606028995547302680520860501743342429196885415842581631828039812171350606876786078094639600971755294794180728804698197404881164499694957684733116309371761953895228891307879971882193445756610918682390335867249611341665576108539651894126272426898235445917016000372324080724686041415669429661986771142795483683116340459939204203027109754880111264745902410362387764477073755768164008719643548377499849610812352294431016558804691734422825833456846595973549008776260430961019276494840342715490207785492672962184562170382415915378289991956183461327985188060464105532398462202606968365174793102604392491530448528268820772822589697691619898883682970218252752925507687848174974655470761382692682138777058652693009502656807810803876664183287100807992941763246726884921079690610295219300111470021006059567260065055637505091850734385400297087227814433464864982990992103067399871196573132053385012808654280525625592266480516621933886172133810044144314642908635137264603983622072410866305933824082336510200514352290819806971189768329968969140184606846481580847726796284042586936328014878911355185140698058177056694068492187256618992611494490629154023305282591226726401226431741827648521113461500274238817091025259908885979163599299610863786702584685498422715930787755536304262638229647477842422749927387303702231571922224173311061463918632744410722527676583726975828720910127185424503820392718579324835274778911257246914718786120046823050266677586529858021394731749941943939383950821892774570354534987559234248328913809022196246221791720728092624739922375086732116222680223592329062415194648931981082772284472418659345415930048567829435385161885336610104597050215409080590540545728944202349475183910952535831779361170189823847417414344419899305145239803516978559245693690376917407175455889377708694006138773125377982006514892718280497272882782614926797627669786487629472426530140606450781446407661015988361632199729153097410839798661234537492333242304737188703242086255796362570867998988779124818733434184999603188574464880002549261084721571061072170862741799750120161597024568672646246083345525918719282817066242027747908252532201403185290297263425657721354284481690354150106482134682422182220507193862772635846948869241265001614348547256038966071751967120924619785785593381437669226775202622027463320917572080691013254408695989531598414292063790574033257460936445619345304972577662956054116116112061138694630978148613208979221188466023352770900397684)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [29856974723800044570455812831878145,13312135857841098865093276167555492855163835285502917108930500748059814167061462833545477620515454301560836446290249688932501045974061951444897078281,289791500574969112473224703885473127435,4679299415441101228795731051898188599744659996802290601876345468904195803260536974007919188450858284089449484,281811994919364948582176132473665362958,1238648568517947723548832112505977044122406481914192014526643846294393039752395654930268118431551746841616,265862476172014913714006429475520650258,212686865157322237048653658938628545555,354245183993957793293813470082250152981,42090562382721712192303946048115227054482150836239208696762788763912208967272585688413475639552269902233972349975,122077198895193734139908817240729586870697360158566566418552034213454069648812253710297837563297714779993919435402657138652195042130254732328,180786691055417244786286724494137728117,814236913868666059265335547311365320483297941468159110,41468604950067456089227,233962301564917944991317048532981881997,455767690506018993347861648,2703702151933648721566110948497,4912455596463262281318677257362,27106119370226818144361888096705618935193320364786426653998507505406821905529843724813472741297874584683756264698419716660372,35374384433056663080494796507847829,217345736613971738689797488472443468874282513507895404141795038254068243823253162576419992,26167211571717897807234519465872509698967030571224493788958844902205817221690704370844,571203541823821841363983599891055164865992228337392657744820776364672293761893622753315004886579937385633,1731607410909717753742985668518839180443223512517198687457968821450034587518344452842662763683,25962752021862366931282220647488677,30506011840789780320504644432993446,42090562382721712192303946048115227054482150836239208696762788763912610397031011289878475521966885212721606925479,42090562382721712192303946048115227054482150836239208696762788764277985806363736857090885692608548461613087300777,233962301564917944548451073376585030826,3723874771756449886640411516142,204715715923878001794891252588375317743,29857420400348812579478538015907056,26367786158194048610117759833054449,1000039293707990482145579717431727451812805179480121667055472217214251346559852876187572586512077146388086107440767057538968911206031798535560441,22068687851210498055109441380162811,30506011845625926320768148233297148,1137511577891686624730932940520992638815472457087589629,2177954044864248418350395662832740449393926,329669314667782337754148404206656462133,6875602641095396278312464697156447805841918919314593158960544331341112,3723874771756359746468746927466,344805887039256266279353926026159940030317779650471597643880765553968815859891576112384461638880908267697516417490285,5877966123618708124673483716254079953046857996860332274122132233690478,10397647096151864567876851001816482845327007452983586200944,37484250250168539914656309943147890,180786690887019922300471196623978012019,281815159004980933183323050765439999348,30506011845625926320820924791430517,36348603698803543262561294213356919,233962301564951795799655915099240570232,2700778631646068291820592459300206359780731,69726994851540753455359993325331476045202974248295767508523267891164706782573827718740683125753486716,36348613544294975410161736666750334,2901971893276794588750624522022908462210431,1393966071032167244403434264433434308287874,904032306555553959088324169678836332726997033958284676,200727545010123036122355527548980895109,28559851261621995177147189905333639,26286993318060046896767398479764872,981873342138933371907235151074264588857644951395212681,571196159151632730378670890803318801924973455618671110546414522557636300198624321542994321651073707777424,315254382391991764118156024804120532444204992672418099159548871910789943491483428137569777139420850678522614821002704,173312929573668208536169780013959999118436319203779414748499058209525645226724657316319967470231209914875027611298843464592104959]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 16330994594821543229420886066975913414621510258115367976713081904434811505245687449559065926415443890233242329495016520472809476977339415436767308173943845855625840721605576241260977992367282962053717923024373408859444430939869912489046414926712322515886059217010057324800580770012842938973880131898412504170536705379488642292521193283464174753446506758639559921242456649747639415616375980217484632832839354224595564735364644582645224250628146502356217493013835223174262065199791002697805082798623026648111467827632092785626071751847223520943034684036359159387543745853445250618473944738954559084380288695388788134815796548409534241533740864032245879602074405571950772839866039557945467733868090169551351033539901904512176880960819082976007210749312215334835359073538301817901606752635580487619028987124204004379542083357266151626169733034127514457859777101870826054470923873252331071304494062980091956913729804263357632095936540126729338975189564396542119445737387219954154836088116624968566835853651718756267518282940687708930227698725316207221317042573712413694622750848586749202757718668248827200192453918183584063228416324600577455196949493616557454204358271917823928024919711927831129409905917408275556172749531533047720140495954772822472449400177848913488516457709681247454673739491368823702328492308307608822607504049438345775512064298995985827396700472960967278551091987868585069594590550783042162255956304882717218384412550773909142034326111240510662659425533128843817648119052068264567702064878786416176489662632405588163657381223700715225356495652153134595720273792393980774737063190158044826700096466182727384723859433784272715978334221968349430839369174042346794381850601066852690024580729511530252544920064521724467333425175670393059255273145915843772926894694015606233509883633953212588646273607516860410340845710761980012652292325192269798941171634182030243378544868683792523590205229605055358587401751259613809150645227928277783131437843056315993364118835807361919623591558168532582231719967049833905415934572995380719975612742557948870531015285039953061965051290934153939037357260673895283566052932506927551537278936817872900315486216486226817301278600128571196474610596178843919909936839748668849890267609606639786035267583364330394987906066047998808978645775816505391473075415847440491457312827635946365786921379974024878057491242568684103190396391314426144718622853540241509538522900321801454680456164760641561398927390189013509660087018858228075973860275880446153568701972220444818570492509392295898111816611410669271256704547701434777234807655572726714073598518576636959300760988432360668758025584951408475054706113952858581807911285769096421682902320258830056301808605162513551741104994590925842993508570629454755560846135672089020312871998928446183056341735487695380916689888999190635085767756420439098618201299206118361427726202028285440800036961566823249426119276831995382619840497826811893947736090820845853778026616143937402378656878326387632632170953654797258303234210)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [180786690877146625427060645504041394034,204715715923878001794837172006498738035,29856945022911246021895213595139956,8511596051213470880781249185194160915426596067702431992368043490649930603152984177854029825679234,329669314529129429971270148265547833221,717525161574549329067330228589518008473068374864370425005232398214,281812644075325390720066467934923661194,2308629781919647840565619933301245562068875,1305153123558599692064260925846475610854763935309635468,134472424053356799471116692638978624781721787178893,4912455596463658604682418626446,40242687687381390667784777257951119,8043350799936638727592340128559071832689072716861935984529,212690516020814649356425727430185983890,2177923469780758495919401224712934495100821,1287211729547928504647561370817046115738516938911129495,25962603507745050016945417319391128,2896650335486922270927977336381814061735833,119857585710319015125355296985217002404918193135514,3644646608061341673967591006107,25962722379007763540757770020626333,281815889647099267244372945263656181662,2874765256281948936106044741713923188006815,25962722349988821341376621411344288,265862475835275876673440246468148993954,29856905399157844589160423312859043,30505942510100885079679265815666596,3723874771756197643273661882279,690826548499898660137888900917242778338527965570398569998451415352349540398651974696223283361738913285147152175177644,8511596057678855227540946801748090843604105636550565847641445716783205116655319077548187669602232,285803573386873259675482277098955415481,8511596051213470880771297308619912186039977066040964256004436666343240699188360013941800509218771,571203541823821852305641206187739714584899519488062088685062923660021984348732014656262193873327073894390,8791621399662655857039366335398328625686483809784507696497727322911300153464774730614230862940262170142044388284569829756507237693345044852774117375]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 57012875495898359794377919912654549954626987520280374586908164945225050121378344460780698973966123867314364194166791171238602344197188640027020899749078359457439163908222120264736362503921162945333199234959723591042576253876782609729485963109748592612144176515076153163590385775078570451055467619691808023099050550038462112270429689561060050133068359341952959997820605635619812116443029958328219941583857016584536996817865601872292286020800418258217920279348654280116595177430150411827204705534001537736043901634615451722289404276961255791677743000261476042221634070216747902033820644238218636269029159449885205724353004082100041561310024966034029411505967335906553462491534071241960830605453128512116994652555148874819704953881739457186635646095060114256179361140120509986711766949135051834835691204643321469602717607742533736857419112532132851627266280227953030746068262355558564167798435906986541984156287814231258982513765599069444128864834592196824061805947897350881214863719090958768121703099695341202052857461988990310045818987063253094202875850861689870372482489864596822297747824274799807859992049246394594795323347486284651012837079589762828036585244991795678765450321315974397685798049231697595242711756534047640116270617742225990093131990916249123515132664027299262014273093882028756217267142979039372053380796820861620543688485863644238138554422455675885956640806246879928451938135357923781957795266272558300372870420402859859631589162948995152915219041503635338016902480213471384232838532150251591440378730812466406299178675293581909538181411215897405128041064111646691142355478248064546197695984236869546891674307340876553711560156835475017296857143172794620987794514945968034219567730919047791408309973252086263350007681193667261527739325526917587222275645225670708371304897319861544319235229009072235251657175757561957487023732666578705972343818469594677833872643604879543585487375406152819084627048074067886244889108983568844769133447946371714213893426099584129705919561892096132542645746776143978919096021342172413267868673669581487318525080058229755888044185982279051218819864231657646699345746857600030513535858398802159376841420519226077884034621994833149096143890733425523170171414151099747538427254760143731634919121397689464318995144140858983356253860121670200110901609840962029528612615657805092643170492071108187535587628783165085334684983399324504976169331237659048303964105413767845411015126461966295707794400498668367808350328980514770028735688885615335849676492562479149439598554100438701538277908006303305438240558131469932727776072528754840846148308609963271944824202048609337267141916417304806902141814775531700397549500716597497338989722325463951023248112955005980210460532196321979537686805358501432066977931475829197329746161477449216235430762467206969438128243306920498824041918969378038074016613116642550509292)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [28559851265248772599962280142053540,351586728002387962581041538487933837478,1039013189845394394625402503493641624272458137944453644531791585246977623231959881964702507211,30505942510102213371373159853072588,150928811496074615739299606399672602806731943075015756128002020253717337474879575469289720830155137230,218001829662727834746766376423557013711,85178064444127090759227918082405688099050111331610770401403089,186104251986504738041974677508349731026,343610791803286033674377261040223232212,23059329904700641910780984190823566856069161174,69145772936278731734951664150665021121594539780396906353159753838938423125392262131687545596303279585202293285079,265862476172035466043487901105787511002,54455112777958980427995,27422946905149826026989546490667229,37159692092101738334143883918811358,21905774902143333542426947486851295,21905774882800077508576728058011872,23853123972658047144816119916896481,36835133924361464071286379633549538,36835133924360283479665662222246115,36672854840491326993900825301065956,4912437462133696564074226688230,4437010451524300507314308260074,3169277634155644652601455583467,4437086614293658086721343987948,36672854840491326993900826643243246,42090562382721712192303946048115227054482150836239208696762788764277584376605310606618485427948591740688342819055,42090562382721712192303946048115227054482150836239208696762788764277584376605310606618485427948555707490592989424,42090562382721712192303946048115227054482150836239208696762788764277584376605310606618479382581587871396337393905,42090562382721712192303946048115227054482150836239208696762788759892945567577295706069076335236565945448438800626,42090562382721712192303946048115227054482150836239208696762788764277584376603316764624808054139236025697191436531,3723874771756449871246443421940,3723874771756197649870732566773,32453915507237153225034192329908470,5397655544949697129464526446840,5556111869978225804651614347513,5516497788721093635854842372346,5159874335076400882013458014460,5120204632899912386988392816893,5358043881839388128300522250494,5437269626206829298261298422015,5476883707463961467058070397184,5318272621038750063339484913921,28559851265248772599960081120141570,36348613619248818894087720539562243,28559851261621995051026607250612484,3248480405686318590380841640197,571198893916031695369284448359262834260457792863785445717649950391298655012506383201289847938138176069894,28559851265248772509870494774731015,25962752094399687139728229582414089,3723874771756197669658719723786,3723877190198438934259764470027,34400957528725801118401359754043660,29856905399157844589160423312761101,265862475855098636879760462186579239182,571197800290669291926107371685840869445316402788704856852709371016901998238078881696599591430905927934223,265862476172011286936547585587996533008,204715715923878000761675388690687992081,22068687872975737888951016173576466,1377018814961397311337922372282001047773227418799972627,1377018815095212671564847581162046185396555404418621717,1238648568618169896569156813943551197732113833583699875372347268360711416373230630753755990019671249232150,163706025371154781616953599482190788302644208738583,9927211731502073609389236856224883882024048305848938965429287611956414650595385410205049449621401141531222296,163707363317855402327695093332853109212567240614169,84326752130848025202152369669366146953865518035159428930664535337398473886282090268378035267092613971996278104347,1287202963437332084736957993318950218541094544068845853,949721497044107140588567874766862452038627292999381920579651568481815409689364176601211839386479350620446,1484751216127785373919611343037419485392744503099007263,48552154674371923910946,26531461989010222008031918573401919493962481853546769949193559729031861775166680965411,25802961154425573606437120358343099903971579288902217628724130075379772668214727778596,55635704398676391731493,330041766593454182076883238,27422946905149825990960749471703335,41945072953197184699051416328708393,43893452080509369971880380652953898,44867007741484650152229848714682667,44866938387828230500183354170777900,44461359499843887198057044671308077,45516044799233774060102301738180910,44217970584600067152969677655875887,5546251880586926886283386462512,10794834846150292915268020629002363706244440369,82526172306845189854554088713088930738006661211788897535059999050257050304847004131048283820528905778332304515378,168090530201500326967235255770181145508164921729331,360820133009067404302280869855985762241053080371944321368251866140927003256154080834335511244705406880986726700488829908954489140,360820133009067404302280869855985762241053080371944321368251866140927003256154080834335511244705406880986726700488845302654148917,2430953611362396539340380868236401094297677196968004233141626540062892783187370294,1624998720284922520654590881599304690756616331087855149405205788247823912163920711989138020622989517841994528493614880621001539895310416930251063,205446964226297297917880554134122239952468393816864914095203458896260398713105599079989242636289622214305783949774129686595124471658019135800,233962301564937288689874613543615078713,981873342138933371906910622617085846730924689570505018,12163225703032797015808861617831786164527008954315334656319,388070205934956382462779714,26611551472500956498200064340238659,29856905399157844589200000361734470,30506011840789337598651277476897096,37402674907395443577681513712722251,5279133646005376947520297607502,2824649826625587333360467362006302228728363250896663327898671231442632468178086013246387062180117347466877860656284016976,567677242329190687864087270209502199144741148418958531081889916817279630243818565246467600787127669842380757548507477,42090562382721712192303946048115227054482150836239208696762788764277584376603316764624808054139163946112115646808,15387215854586837877755808768153240363604795534296157031039181722565266267270062992857530433118563,38133128896325399268616717212524914,11304740793658620999348023434665588310933282274720942662065,30505982130226771309921205776720307,26611551490636024402067829469487548,200727545010089186199406317931283915197,3495972896744041673226151109054,244591987919674398055284646012853330367,180786691213895330479694563797010489792,194750936535881156862761511874672274102826211320260,101210694085,5138008103359584007849602789076565802549090678251856530366551362291619337961176335776881722895809736918278600,3723878398533908756912188170698,30506011845625926572969730588189132,7405898504718059491449995953462544420520416385173939134936,126048834611672275612683168731242234897951663018678027454633376729958526088843434522090106618437018079,1032592052504710354240457873304816004799097534074463434684556490989184936631453210956908754814974090650089,23059569502703561583224357057891538744301953515,69726994851540753759005757447337368861440117873657897226710378617859736115581696774513836552085414380,126048834611672275612683168731242234897949051597230547630317692264078361644780386465833758799391990253,23730502899055401360795169110736554404676870643,53062953329441061033003599396315009646381339704738879132707252183276064941938767412487209774592803342071283950072,1039013189845394374722643260413051693440324952292600199784579026068621815813013308493491446265,306411555902646015009340804441276097020,360820133009067404302280869855985762241053080371944321368251866140927003256154080834335511244705406880980681776242866977427792381,101210104318,2814896167119304057994264879592596118249983]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 64360973480462674857305872006789463967545236786446091740943904758443949224186075694955295133335381372388525200051150986297177479349739839881323447816428424276127832495939669382211167645788328652578836937400278481620153321853369231356710686012220909668634569314578329726616548021399954373272653219485018712466948092968872776444322111316701300226871224095470620259128421036532233421869883440702180881168499873523385684425245162566303074830160905084429768287388906822085127973601270709140426939025920997638827037740216072242674555892559788592695159275349291918923762378955532274413726384383041630546627770287249580325816998518946593422689836756075103555061841118477192587359524977225078327015298412730576375767563138606168016753196528998262703364440223868811683050449115089358428594554337358474131458537216184301512531476620364498230805081180277749143803209194378796158821886623496379929881085583676931835579439059443630402402428926244753007031076319461092198484026223843855516424082315077726424531347560635927664433557035495958315954184911581597673938887819173508129815954191121322197962039952013472316076333418266297568811033634681219213274986431397221767984519911150491951950241426188063929169962576460670367864091097982143692649193810269508477963462431679233325405248803849591315494886641019212336945332000099861639171014690054494118793835115047549744704932829386927109850783950487153947065268329624653947999611215988697758786979196809598654222669040833206855640334597132148477825083363086969085542243373307769645902587997417403149750242820547880120892770085830115119791671945966033327808831093883182366826750781070092380774715236986017188184047206291547099773139678849098497253346483335966639730191731982268759007975966695072614104859588493379881936940405216820830403514882316512285615405557134913873668082833326290579805355537706098158453689354018095259551560925760882789059967893466109624045796844090295893198133475099608769791495474972320227583208887692334682620801711620064950094066764049429800914343252243871816744613209563056210930950332691849405010366672763831495530154261679222384224888077450564765621569506789151839974791831674694630814793609995133867284856016623224396729360968311130234257612954053086178236700398652857808454038181620667718939941106342041480297228288249394394873684304695311186222603309961133632796907240622868003846422128418112567650474698735160013023760639761009988886439598407034815312303705908397785745554298770374633653967945975372898078892188539006542600258024103826162270260451990707934749914915581541473599019474312968132913475544718235362052105847702865948674530106823725329176536144850474270760904294966386920480458577125992201369933238219110289279824266129892322902552363298616406339264009238786027623593552588556440021182802551760152956491863933308183706961464279542362171080155960687890931565050901911708489388894342532824536454402193507326526586909598110530774396146557241470973923654632372557536732438768137924184054168147070444997431051526029466128801792558450934772196291119876107042859847374757986195654915137883512680809631781216103933768633672893898342478732161212726245938775992387929329681123817049179165295080759897551164253676866058410600387767580797856941531198633577239313989759185710254260336027780816273673146713504369467306688624096619006311221949921129012)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [188919649959316047218194938436121350504180707205635,22554891247294107745196891917361668,1032592052504698130530201821043656195838286526331558385553402603084150176683418843214601562020491921826318,244591987919657472651088220817162936853,36835133924360283479665671080616470,43567457716127399983701145887613463,8511596051213470717727893589303719475475675929439380884614733700968793172143485609904463539184152,2510172648931941859211061799782481381859866,69726994851540754001765262038441620361301770501953056449734479904388537098213631883313896340515299867,2896563935017990779398043879188531699065374,13045727517036719166927110706241671148081301497456006079007,26043812397297517586410870532743720,666200294627152110630648422113669149253374194248207553666366017446744300423413160180132287677638344420535105885414035,5138008103359584007849602789076565802549090678251856530366551362826853561597246825271068477784676239132435095,2824649826625587333360467362006302228728363250896663327898671231442632468178130625625819864896431249731410595196415615719,69726994908579253976721484457649527330347393484006099134699927266482181689192091494182009055620473636,69726994851540754487595548400910546873708556657635267789147452456596388760868014412634581718267962149,69726994851540754487551056194252899878572596078769333156871417673557858548378548261550592104394236710,8511596058176785570229727631746175600457370914385033544005907718731054918633543359170404990165799,69726994908579253976721461841013192750159132755224913158642410042551592668419170282242698495882535720,8440646110385286984588085286333833747025420216571759477543837332126754198366913563964905875163691534080123689,69145772936278731734951670118908108456326569845781283222539244839407683975887147577489983141043288289078776275754,69726994851540754366089805266011249437829117498195460007022912630896904726278369796811235991165707051,69726994884134822260692826416503013930289531478714084837006353286124273503474839093219455453540492076,8511596051213470717727893589303719474672010747880654913069882786378736631306880914405427620455213,8511596051213470717727893589330684360062569321578790855708517834492462541980550702685100926149422,69145772936278731734951670118543858039034245644983884115009835044412232693564871417255268314217243735602799682351,69145772936278731734951670118908152920488836975200325873797488175564299631561259183466574292755547327720558011184,8511596056187006957367524630856916742393381674256548339106753814088886057958470645048970185909041,8511596056187371207784816955057714141500911084051543790389076090249120772785296689602446162502450,69726994859690390544604867446036237390248754079263855551177967874258380717872352408606628804665910067,69726994859690390544723452115794612089222984324449877987385093330571662885911975858744203250193507124,9101173711790894884139085773086563907114510698676822750023770533365425834529107289043705530621679575828112181,9101175952629596184528893994303873281247199217004796435863344703149155486385209211164492792619655430785835830,60127369418428579171559035109281809303697648943309795978227832723642187575922680833935656968329904331421395297079,74556815046991010890867390653125316802567255862230340806652480125913590222924831863042905582578274261738444661560,8440646110385754243976398439908915066719442048383891494352482407454619526760747604872520777502689111249625913,69145772936278731734951666637645498051982341887524588846051607472371244050127237100218736040639068239986929279802,38014753284896273522375345358366514726468488700023182086005937473216945923176421108788321211223122793985606548544062461420347,38180622491909012236263338773442420445972819108482390939810562303913923278443098435012455123642208702515346728662107670291260,60127369418424751382597013306547571242281559750353227081850214936347281000613035631624241239352407660446626194237,9101175952629596184534364732340845048722794919461961264050942977463117916898662670624138853758965961126421310,112945663029046891820067194119555820869993433472454034697533831750776579160994275171975161183078051671102533940997223912752040108320750287750328815297343,9101175952629596184528893994489146956738123062988895177394927922256268376253923067367870980953273559679083328,571203542124207261395920503158747268803405269980757648981750147649006434743059948675180675986620734874433,334955385490157646476284166001124036579056891752421513838650676253557049397698693436323721372570848811827254584779586,4640544229233920592755315663359393530579151233346571341662034293192934689018704307556621266995239729641306992685267133251,10275445003177511088237765321091370858730429052297770980750232836144656288877381297717627452345079615490990916,9101175952629596184531380792922408945506197206161341067791526216615851054524608907535701108716201320611160901,69145772936278731734951670118847400053444515812315050037951009873575108762166768217450864003238947530166113510214,69446386386874329200802720382864015959466089271154163784536067591312553216753979774252978049778550492305677198151,9101175952629596184528893994489146956627695121440246156795971828459835969014705323813144796070673172098294600,4640544229233920599475096702574001915232571200608683581368309077254606596827778053099599368785522409764745350794344244041,567688064431769064156810352689115263186716370341946041780900510318673313870511416507168764323649595074793398748685130,360820133009067404302280869855985762241053080371944321368251866140927003256154080834335511244705406880986726700614948291243778891,27988463658179518811221515003519591600480049820080444530498936509655260572488831181647,26286993318060046896767403043169104,5376892614970221512096374270830988413731135564031368308728569206132515351324979582442838428298673607637791246180218413915,15386820631307650831626363370512968127191046337552557083779015168954878130466355769755097509241692,68035411471235228017501,1229689589549289469641987099311114659748259829030812870206100988864517548994962626718887069700628959830878,80118163882995619818290415871328172201749202668162724043255244175327112911259056681189022235985338785605206778719,276497598014420332608055647049714869088,24989711416489013764852949767594850,2052702877929124645903210152585007542149989,281815159004974887521045105129060311911,180786691213895330036846605238414877553,1032592052337811901239971796276826201563685310662322526520210877217788334945263352448912545929400877687675,68035303147321201763222,2902234423838251931440130062349815307674522,676029001627697357158609262257154101373408513221742370418637145185150708125745639521878697118577669133036494067442587,74556815046991010690598234182774714366045797100024604679499398971489895307588983509311387157824435879142588785564,656358961788357122003616001240847316827702487563342187944959405739622469161679696979911750032458312096587772606915543,126052639354888233484553624357320825415438838432585063680826502991286350957220966338334043602226881531,1484768762577245729468855177945892156120859510794789885,2510135429655475348278665278455581005325310,126052639354888233484553624357320825415438838113808031517761956890721612918048505903675130068206724095]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 577720749419999713410050678013398222322709953320830183482351939512844484029426342518056132566092359812810171768170020166481155025420062870605029612933356363983613937115287970370275826684247011457211710137138447828738027381105956025758642474130576312770530151360399934072389047513942884707290272543949763261921424208291108672771528725820386484630472211463272888420073446632785392280614687501340047452084223541875340920687755040089340660105639691339470438320979350273059040301703861747872427178381592659982628462924326224763797949884024765343734637388971746377872412364673372734016834537574009806019524708200182911219292312343784514174587594368329937663665814996482454589231455243117360837461196108827084009536986500555335060316245816608724846401537335864523811139311758784881388291765325066926614459289907373347428136097656544308658727322909986607790365117952495145530659389034438467677853171416193333782192925475810885430219771460584944281071480426964001193125228748692152247619279348926506095815637610872867190522601538837708758556918921958776572481244972449015655576481677155725109607940969401733006428576834944813829767948203946101431957333034323076634129653987141927432363459783226097681107833242301682969360732432956143399969320800687661825968162564165907961814999002478319264847527684635118865421727796214119031025088380540511858045476123301024065776387767847296420808708744093903501812512953294803596771458669410127139215950350382281126566648267792274704462333619663897718828095489389101255550604057949382843063921910587844835057194385184937742195659537517342295379249776082602757106474223042369308415324993378094193190364499214540524484467598483640616480517050273382746974393681453719443215280472124273786472429979285481379614567673615906902819293270356033782897489255141995830184452384773856709264956804670194518842569254505546988104186089239246114954185992152565835194574286664905939473281915599957496516119547948294523428811277293847774824249386927994676681997201840600458692426203804958615383381727387510857716919343262416371384052153071702633051975739500745837679634074898819431734779273223223863733801278033078193512866234357282984344324743521321966131026876654151361415609790834244331857861058370363145293649809116191909264829023421350763037963433509747662188080893944874207891029606208778601380312521846069764484063501118076179175563571838227097460267263794194644051102139622818811241947042324833393478320092042693794071776991388722398780757836878767803478717176657974769481180901386349517478399467550078459967453620199865116216319457805826188532847010874745130845744966600572349279432150584890367534199056505312852570812086926440164571974704518858994746805954168933578142420300370175166874280759683083027893037614496067886941141617126913324503777660279586924019012460895751570711015589503737049841021223922517803080117754534466092188502782624321018459070426359025273932455668631789480002132906147282352069676320379646237675244916449797231872129237708724847952233573939855910732050612623993636128)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [690804753951345286863213902298686785312264847320097261706845472986531002598329345875925203553665092874146025058706433,126048834534263415570929021980250364536724687854361766375976806409880990095884378065531397522638087192,42090562382721712192303946048115227054484138620070215791974087254783257548594786692622959104110530770795501823001,2510135429655475339812642766291024548471834,344805887039256266279353926026159940030317779650471597643880765556961971213221490532897892069473461033605389745234971,15386820617878769862925571915481776604000378852032071652493398045388824309214294748576367975179298,107073551523472884411734241535677426216893965521091848143217752,30830530399284353119661683441018101,30830500683885788332508126117274871,30830500683885788332508122896049400,126048834583152279306580228234080316402071768532735159282390960230640986304093763140092584110890001776,36348603698803543262541502466762097,3169272794910591327533938550258,15387285077501005064032424848305764821220561293189456972383051378261915639410218005819718025455096,4650381185741978800716337512110124758923861302583529363426653930802931814383664346033699211481631845697710223101758907903]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2244255046604669457278603420167046742882734101880694554216196897757539098428178263846854727380136836163406350766842165279382905088578271528717040596136568958876253875523439436696382975311093498963662492270571547120524742702956048470447409648151868265682032241448470588366543365151996150976956980429696298870158766770864014916613534067073684772518719210137636647979670286830298716427810074870397554146667795787746272920453313934118070855138889713679228880161500904601861049282146410712330598172402430659923038697819398769048218705510747611032221234592919262635073053633858215442417004895107944903463750934057306422010797772441235021246143141292459077169409722130812516744708152588913463988718114884768278367417672749854801460822490876068301830938177903210519534900914085409018541463919303915948775290801342199438471877192420867445182785251352036802568076510187008538711516873175224913021707394901530754427875761417152328080741838793316889853568163718705479233177468307772389202628218092713433981760633242276996076880585852306747496371678849758383626296872537216551826909096944884100766057822469109306261280261694767592018178014708252453830094605962900001307364163577631649969709322751035419076264185910864411374996224904848370001679776567092090145731875285655763048344548090518604293653487304321192944484818437953167712656716149494211109971943786183994819388308224553255968165595691980875593480910205831880155665700046065666096752092553162814650065900632170648581023776063180672827683057828350205400919159884432728763697993431992881189556397364547216258124269822317777577656589584521500021505479205906948884765705768539694305777856049649420413457917423810805141673852951811100780646372513827077570189253822795554839468156528461553888890875906696077091653673088851186384242312925415468864224396698877207245862336724027444416861948014040103639284879297645640871573743707085379552477687992206463662993015865229145338131487735453396351606092365563885007434541089711781549124497169096529341949719098713824709202330442646409893889698948080908532808984583906508892064611934047286601922018597607131293696090019242484016396596401860854626014875693698667257515043189129162408592186998544281856872133914817390322424914757837965842203053258067339775478581079869208118509468597243439099071007836472759397609866089403751904104264965800449503495296795166090474305807290396911021663128561195689190023158375744342097949848512376103167463132950636827859986291928974088116141488666445143648412585689209890832629617542617659858564018671976948737825748711760393944186653542723882683999681644406699986623345978734262090588622472202482634077861217336611182101123403889376389067044486874350299477962753520752111966096112054601008964094542515699773501118240045984835707343013865994009461380233848029863794679117453548545943969815183030116851933167575628237119003859256294)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [30506011840789780320482649636120328,877108569188086326858592593098039994441630826592665193215326005048,1032592053138819281819100518246337050892122400384801927206091203238310864024945701283522421304631087966054,40242687687381390649757184340436840,103855923787075543592468197073193488692023233780086462067582825,312081798542117194428155816835999361678794386137611167496371758619747240691960454188650412165249683479754757948772319786117998477,9101173711790894859692167258454218728896196195328777660907474652339292586358366421509749387566778833361282961,2556574770908964968740585636275183432135686534724736644636844809050441018157286791877896762848707315792927828896746032899154520418243,21073691100040983117110054163590871034897213841913850220264132052201599337673795374494176026232611597944987684794399904081865,850780496270947030184113091622970377538553910440664842034571487215,20563339771272406733004353355619055951843272696,74556833403941651943681071455620188808816233623961831653635575904399159693902398904901676318491693046560920283130,1032592053138876320320957412707021550230338265171641096244997544909572974645592661531794321287703150307323,656358961788357118175826937357298390348039009281172889249092798061846309950223947181995999428180220687621710623647743]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 13852545952548602208511218549166330103240324956129335848626033173686455073758655032391175388127941251645082204818524540791777090830084244743276554364563582207328459986782684551903682680738687215776851264707176830400735739888434389245014298896911217935091006908208619104995779844991434837320174411552764733231992855085957557296762478606821651643945013244133624165003059976224980728015525202186559006809403238770346262134956501553151735959362268838031662968565723577553842833504701588351104816492872306490098221637423779971108243665865343546798081374201816409190480033240013910199775633600282493139172062929299535439684153477198851876315489570420065362200723346416827693201806948452949345415744230293084694153823294686826178182813745206428461083401551688613432675165805114474051570879684674054985469819990741895555781364370029738076750173486731339802734759156788912308366695527553579201197985096314271098896163695060809081628065417833414218044353027911489684812564576890223464770611118843306895750850556767171317809684429720415316896084810106131259149650437007887591004569115769518756427826988814918595440641786084477043862452236112722572605396085859239129800747074259670584627708803676330528865148342428985226685583815085890189499669576896114183839019009333006244854247071319961757484245807359196037505749944735585058813141027277906746475941845171630647613308251233041720159234497852819116192046706613908010842405902476403129366273294836890713671598234744463942374393470809219638038090037912465716826997581711152779849595969620589028234757435339493223493373026427374693776850206862294443054592834465512864426225739868261889944062825042371140984682438741925816644575748684904330820787853804366754733984780072226808937063726716042808140579673995508434868623715853837495103721513372500819151826470939046153754481210053693269419207363804928380306139549447878152809903301005454266761453351656877671265672759685635313903219654760168485597672409433465787815120540172369343039740212613914518787624079949521297208978473735677898935742027565754318708645879134949348429525255531498783803939577751180815468940140095150532401460250652168751683433634533117098229795206298121893409334192578170286697254629932308689242059952898243355671455675454491689325444383419397758018156056770247947136808500051606332594386694120605125665785185844112500427122392912895701883257150899974065173245287238569251016700012045380418253564653200855243071844058094522294323597455586967032740914568704485561173934968366711499187998707325480216523437985831446327634623566289331582674005124245018600055337187545459004851216729105072140673284193111518326464265262138294383663196659476041610992272455024011251550002086982081827310629164429217584943797368394105287649642866331834452302700032318771111502041285063711169390724746549085377310054431201561028)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [30912610779272366369140161559668747,395289707478386692770086446154468945218076195590755451187189516481151802232865172031680976031665915221215377738541078,4437085405367838472092169283608,29856974723800044570458016686975029,9101173711790894859692167258639491499761422874780099655790737491072125372555325077396221017638021900433205363,3941850151993125098955074545997,40242826342711010006213884897700174,329669233399483758415451884721966328143,2069001871613459173593639282693170227161424,2836646320513669412425570823782266377972049,343611846874858987872655140025574599095,33752148195119669453769498103228896,1878274002845172220657515059877071304588750773627021128384346760170383305697997889506988108278,107066489577455947733575308234805715739897082639289666769103351,40242836263157024138059985339197944,25962722369331634455210688206875129,19180029382980763326010922409612572752151489018,94766934523,36348603698803543136440712900684285,42090562382721712192303946048115227054482150836239208696762788764277584376605311417964396847731340657147687053823]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 746926714865097729189609123607765428942567191666248240682398348515771162158341292683994432339301420231029420456383639181236350510459632575434165483223489386168830134054663738084081781657943447482870942462740765961653566828184698033647232059145451063304620177099303870121919364043245681504450990161888745556587024018325325934449433046396604833001166563559879232715833107259003541431904850370632008122177222548351714809014260517731643849142399049971079387124348415921367724527507444445989866346577154645952420273441115647383664543802539433327345002406277455367512030493383743272984999653191404210141512584688910376547996276991509531039854856236734237174009090196746456646694859933402702428353809335453098588952295903252442743541426342205967744572754938965719607556002716616342768299697858911656592057902754461828235320220338807444069800823938066891647581644075140200182165792824020034490234157707006553404188721625434241122712933934615077421046137962036152560107750533287213549817083889715182752823131517221820699414029084163588944273035434126035470053492439867451737961524050434464507107649121790122758192200417239425557195578233371373251335853942149587935064488348525267628025420607020658684980641140848637909927939789547682791244396695053286706553766077181435956028462772632756609633040223999768804800873535608832013106879276630834634267975527765452041451176761049051610033875076893715526143234529052552731557162745039756960776267873816901550012640760572777124248962226079216658242979988853607588143929062307452666103867877786704387394397942372931123736157568761212057830162673641236992720327142490612162011043409784878917696719634440091191162765634086106222338785597348447439906390365547972024935981015423759753081082066642570568585332120875225991824185408365164208708253580114856286859198747911677346198793150680389581973146247759680519702320794260247113025250084646830679956092526906921708111919533404220281126756037672328847402129814253453340702843572792423943772513320000977264636524607101665201787649108035075617421124193634110826863869661368802222994605126345706544664700661865426193012253585408195661943326003917956469424625682117332397960173458750027681511638711973044794752077555185836073240490537974805198967390265431153988656293839936550355387468492639076250849243579573348994971401718279414323168030604016727340116403932443576830505696171770849697514481728086661132486908372516965617715754607503628409897942635649295198622566690835768626093515156315684746711900636553757294041769346934927758899094928801979061722551621682159349687117088247181744025492515328087219998755099372694739021191855555229890858983356870612675755537452669558251006920709109266042009114350691152157084222166340895611124807674601974329432455323022222216690306589457769341830556925831769885032860537290179327416090298099722192707074388604416755486450308546147060808446897502494498074500822442)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [56670314736581668871041841592983431320430388099862058454113651115549538004516800635066274438028028888813477669385,2204199759058667724384059618906742336692309311265643200044117992511233243100134759569700268555,3644646608061215570974169541133,4679299417081505885355381186939035654445540535969359537107637030189426018189556116247083855688967942127593999,4679299417081505885361349430026370386475605920346228916598637499450276513075001918684628595697671818610584080,4679299417081505885361349065775953094151405122947121387188842503998994190798841683969801769653118342633990673,4679299417081505885361349430070834548742735339388880174841973656065932187186607895275780307956710460392319506,571203542291081248577545197235124588082888244616958998155478510743342755123511174852502057426584728611347,4679299417081505885357868167415966042247647663651852428961270463010350753164524647437528191477622726763588116,4035079456979082640215146482179936335219429577011977138631744938612927088518723839941610939493915249111857105219358927381,4660468099328200763586421418424169412716868121657004430788366343211808355665220179611264852973503643762327210539765312022,563979546506720717335901166481568892961136856560342044443261908958493207192785956477272819992063779918480546736482839,4679299417081505885361349369317967504421572454113044328363671666875062792695641879565490791356912905947818520,563979546506727437116940381089953546381104118672581750718045970630401016266531499455374610274743903356838655813593625,2024940591502061610434207059397441657742029399133032829940961784135163618630120451079906896411,6917763029367879500874520047328560246294267964836198498002056651720976417939794989516880628582452606630210086,4679299414620748675214311196528994041722996976643642560369322258997996194318605333049081500126867870307166759,30506011845625926320794541882059305,40567315194272303165123300609862191,218001829662727834746910491611632871984,40288013329350044789297,1256566526722478551586978180893199707343309423041391483750184067477618327064243077050785668832615114844729,5138008103359584007849602789076565802549090678251856530366551362782252071200185578987997041239379516388911676,3733735970368301969457898138181,69446386386874329200802720382863897380224637084380493058689516892630393400621068732587108021299134475504539773511,16713943599744963244903822275422792,5578377235679351487190367142665901507779149022560354658039357598025794552530746430945533046557970084379530522301535726155,36672854840491326993900829864471122,44542449573744375997458735486315091,38332820833690675181566934009489245219203395059397860203217460483757953764806667678547093194973427405389205449300,45600675622578395654747,446104105512724192085256798,222057131204896406683172322248852572115421173895773107039922737523231346421172985346245660997548669603755135197552229984537520746,159521964096906267765309424100031900268,3723878398533656491556548160109,14117795170477549340507207935502958,3248480404210434936088977517169,40242826342711010456573848172538482,181246186838042025835265389590622608872914285931123,289791500822561956476607513468725766772,36541956938211899422653990642808972919338143165045,204715715834702797636837746145348463224,47371563053654512609913,16588313325583431681356938015947076695119027687893417780269581156304524961938714382259677944719998,25962722379003040868005932969011840,4277165380193700685086442446631060776343117467678431567738675623815458677905685366938585459146723365459881657079856999041,201928716285268352782980637134387465560846702434339823795428742965910901536135539968813699,16415090826825213277970147000060749493430135430,285804709538530755002259443099572316807,2308629781919707270153823796044928323431048,16815741970008914239983920435246957495251479180,7358114763638140117319162717192817708496926688262625501527910554934188022121823224811195917566555785294621328,94907467468653727685538685561496808479423160097704238918100819897125122092113427771479805981766202889508099126266123772440676233354338740884,281815159470450014732120906811516922517,27259962823594870409626716788460739083953384418191322269662989382683950882118634154649,571196159151632730378670890803318801924973455618867296914043535614708756948418397745026138556861840992922,28640545140307069604022170619488926,212690515951475500046591039888205818528,1110983119115099467690468077812353829338862040930331017812151848865297808512252387258022992408026657434273,2703769857682865580741826783907,426754503997075399563651748,363527818257232262563587914957687992420190225953366017242441787606372777255938545173729617690146488050152943285620880219683531429,28559851261625537006045940329491110,522114914574426353159966147496995183682871766420580805442375430252814739115165254944914441460725167974424513014246055,2703893177414832305747809315498,233962301564917944548577174166419581611,25111423198109535113332885581654124277511383157483258131884718,1305153123558599692064260925846475610854763935041202863,44461359549411616743750903688964784,45516044848801503605796160755837617,44217970634167796698663536673532594,4496472679249391230081975823027,250574081778457597195904783995239508660,3169277632975053034082530241205,9101175952629596184531380792922386328869862625973080339010340240558333830594019886762779896776890760873224886,1110983119115099470177266511041774415841943872677155907963723255255168323995406967837688634297222332263095,2009142084206316353665429595411869469878968,9101173711790894859692167258639491499650994933231450635191781397275692965316107333841494832755421512852417209,3723874771756449818464516483771,2069001871613459173593639282677774916889277,14604573000965189430679737574402750,3723874771756359772862395689663,281815159173333524528423154010167716544,23773307682602680281098817367513705334549097153,48253138119920250582285943134090447414315941844574640037498720273578100858504049320273554225900797022868181461698,138856393785606277432975212465941412166211096685252,198362965889576265336051972382450058069370195046087728155126713511912182348234411007485570957021399508403631022136710304296205087434216680135,94907512945982050159321770105695307652834886762825328370105510335922750849533409469795969237805985264814619867017085062753421627865174223560,8511596051213470717727893589303719472663142009180980836635262741328709184288544778353303812680394,2060145019929749903983484873419,2024940591987773303985286444558450119279816652883637402980096519763547707304615005261360376524,13144250228509732085025277803941118475626628276869793131213,87588520700018228645897998331171190035591585080974305145957070,36224031551856576092675769817607366316847058720691598761213895829276961487,1683021522992006736202524197845065525874676893002754165379090852152072632501574293565338614755273927933643604740641666537352844752293580714912464,122075109095213681902536586600552667457617819760757039435482448390411541328107040550240794251962096208904926664867903806692744169993095195345,972118944899769783516707156763274969553124435884019347036125946367569234647795921669734872865483188710099,14604483842678171126063670352784086,28559851264043388645262002928757464,14901702353009220561866404942704525680796650765079352159784111271819608190672189585993627496806915880787380938535689447907606203386145498,348930787247542048227791371861170957019,426761587546799704031472349,204715715834671364975213941032007903966,1317143285667613187598888641217491863435376766791985887,26611719850481367213785215750384352,1053718575729995875105113833959558941624897860394658530,980554908393378670689491462885,1644413893086047102838886063731295245511398,13470597561009150869015588264451101484585691879,1023782637246374174374468139226923248000974142375570155,200727545010089186199388299134727924460,2824649826625587333360467362006302228728363250896663327898671231442632468178130571177317438470187468894836138739272624877,8511596051213470791842972774361074100737460579368651024693088443131287521720638774323033644575472,343615579006593158382684746884321716977,172635677622669310568094905868248971483497131967830462031077566668990997789507046470090505872849826472091385940994660006692498166,134831242798593198850035110392935510854925107669763,2911754666534079754208972745476,22554980417666104367175560438426373,4679299416808099544759991676906456732413886175518248965302399038970175822456285503030232627957215781120486151,4679299418448704474562117383373723086779863669015119562380746127409367087512502064011478305297769496773241608,32291636445128713828308099138693897,254547866806944927759509221659836494170112611330103514198498687814212730393889557124701714896903576041286016901857262579008776975,226112791912876788068188981815747767558234540727816880856898950899545548146879351009418581819199769812732802354566282467845712658,29089035098830401641121909762846166079370378858404113623567489578460654055758985928101808899089216092526734495048512909191955,200727544861498903604052904536343161621,184770399581520726975902191113914657558,14604573000963122890918333606112030,2024940591501883750165641847638270500788340920634696290763617230604541140668109647573191600927,43893452080508336954212252918065952,16588313325583431681356938015947076695119199339368443049883137625743906552219965531837331815901986,66502338992068549752119530147614822992599975045924,22554980399532217126999318346279717,42090562382721712192303946048115227054484138620070215791974087254783257548594785800147409269721100145347375770406,2572472060365311082754304677552222807058829709667875873596696595794947554622439077656550667829820504449197356455271967528,26449440761775526821899136112110377,3228691499240032483407235754795,348932491227475346269392866984326146861,30506011845625926320794541882092334,20892646864586795759316194190902671780450075600534528195668786,44045426392708423376743270246092011992316049850090859542022932878531128327167246195597596587488452988401700036680765369592627,42090562382721712192303946048115227054482150836239208696762788764277584376605311417964396846993344793409738615605,25962752021862662169265993107385142,137394892148245466316869732586806952464659808135992,4679299418448537588350731822050781396370085807458775222671929439641169421701862504065100743371608641587227449,104211184899220531161854763603869502707336907748095295898200019994827440126909789340944993475737233652392459755298268367240329591761328515901,285804709479109633116561196507926571838,22392612161006856970413618113948479,285804709201811064316636008327815834432,11196291815866810011968004041531986138970041153,671103750853148047257074382244636149647773545812934189585143608509619992904308488195451913836717054677935665568656198,87498540587371690445617816978294158333599440377737678437867459519139448677144817625779534914155293654,4679299418448537588331831535519456679368360268596132157517588000436698716340896351181196771914667250308721654,314022468269594011086328297295199820487206199641848783971528141739442759393848383686461439670016401396773389011627007]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 163530806253400515916654045866958104584825121853973148350445885356855974378232408136252262775197705909958125661994177097070854489250059889011076512733322807662330395118932089216151845840859677652923047029582962430400745828652072696217394720080820802499349452716114204845115553453320085273866707600228875694644755262199425530535998722842950573632586372341678297227672357355032002070405820105000230916339554610006621603629996190102911853890272517256487938092589223247190616881989963461995919393396897115752119879351624610109887264423434635671212617889591624024067220913327582176510997960316902680893460534880612585574880751697709734395846489718816058457234788246394545972055176795891803459200267576898145739853070007477354343828596717419118175616745127289361993667337091913787778724178400248914207289076509741920239941203733616846864895736178763464058928508799437779798467740167877500584131482452416475220523552302077326875462979192503513219335633216595388299088665917600712428356981318728625756542081024122814895178816295821533078883827249982612835078852302720674090762475044022355135217510595001847780835053669859191299082558413223560182633415523229261752889110967765459762357603454946236218780171204414045429978727142662750400653178636942395930488831699769545263496976800481746254469044285692320452889513493940079368723403016398486044862288882818412830487527840411970110941691101187153880360068127758386202469702588279164988441210155396838372219659614767477184407826879705313679818576628265994273339932926590942235422382722268351290757454901141202143966724917925593175114479727106064068451897502837580507745501826156520461210949710910938488419297700624981219801490616870374462010146341943589357565639503748691962460129600125330987719942091623249920374454846502651051797588101934047265082144764048736021653045849297509564393046474588403613052538918228355350289828257680130726085700592782288184743336305423257437312381791922660090489716853241417385054891015330886916130474515683314109266009015625192494401317518492644222092330436800784812957795615914483321697090275906133756227693972249721829728007586609865344372232377175947782585918847623717620494634814136172122147105497774902586889986327090454450855826726884281206463685756486305717163124843442667033573204305825902859383420254651334126647891428576648774355447438256459284287308651149613008460863415435721592611986559979098053892503666681552028965414222888940369457701407104393501150805836607513791749432264212615612765643857462285680665726481529130389558531618134633337737419150123392873133712191009570177931938220489466616570239002220938014129940505535120922190893913998300597566365461281389470828735007238822535565341737601674985572955238638858114059118997212759321068711602936289574660003822018906840867239624401525184768397870220687050185720325229070753128536558085662450501335768996064032063168833260873949932027148708217353554817561510326725081274459979919537608338955354691728846667057090875567590520515349905994327017364897623622070297809527331864019080728395903321907764080974183827131900636504719360537573185798836050399814002886273385873474671944067284765891783709134197611862187644064048747046354682190499951297693345172689243917197432382919080153278410556143117914919547556194086988249411368487240679926043124588830904566069994577259928924380915746568885827892135977176138019778838956908886101480520540126250912394986635235767486602338436519117887369070378186610603691777461459321711581363875052141224047082636149130176644422476127634)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [69726994851540752119634318597336159363633296322888623602260135485179529388888690005071776919935101993,492563410275735563326268107805171291073213222871343895695779438018670395015053765922665731383844093521775582144212010,447606166437992490392351740450328299844841674001001433064397712429,16950243382032016258489582540312572082906770481,45367538330288920574716538691132164266329522977007083845027296444710523638372062291149782741616652867921296340864575509474355,16950308711590272831140363584301844052973497400,10948041819568668418659565812798846891606825651020347424169588195146505209627900466939683953290303,278644593320595867425281739901218278747926050733860478624069801983688388488257,26611719850481367339888204340014148,26611719848063515574542745813036102,38332325388706213320596327153935669830492556960142128897804446208704683349423697812050137942807532741242325675079,244591987919674398055284643812219464776,1287211732447025380456542379216689491182803934688586826,30505942506474107620833176582925387,4679299418448837973751864140192911327179246621205147247318797123284637152714009736321425228446021630537346125,184603136999525951738633809038212691241302828897917648359048192462478861678707585552494691349838736760699519087891220228096741303537912360017,5138008103359584007849602789076565802549090678251856530366551362782252071200185658222205365193410975633615956,171944240902133045538681291045175439769163081382861501906787223790600710942364894402168542959192546197041641415669868074961751578521240710230,25963197756447100751516811624721496,689573441257728119825040606800776661964828525484950655697347094184526445339433315301155793679509448523551673455586393,13070103765463135331502226614322835946057890073998031694941,26611719851690145459447255248677982,13045727517036719101590237639160722680409099958580824583263,289791500535351403258168309819045751910,12721091906643131245343599072737976404704212371593664050073244628274833999866917644158324398893705279833063934972933150297891795869215848,60127369418424751382597013306547571242281007570194042491831309009384145325197896519369750628442112846984999185514,875470296023690603337077613609163003635685504832145675377007275118,180786691055417248476049887996368333936,312775163661742035552909969361991760282572144523018974935277544612535267056556649731910132385720670005137338758773425274009791601,69726994904505182023926507876159150886491075222807788206673829615621368361776282716930148837510720681,199442100103219419572203716020023072336625521681974100358122782561560485775511001176845484,244591987919657471765212089342911491245,1922029796976808777469407530100312333364402,371650874001726837348077884957754956684449716889728951193940413941407749725373904635622109706557648873012119538418529436782668980,205443057468154210105079978326324357688180379734472866177159521593161034355685294304000332390434063832775672903440183914256110332007422209213,199442100103219419572203716020023243988100546951587656827562164151841736925088655048027327,41945241321511058780127383565479104,252563705030939839641123597313348873409,29856974723799896870402433857531074,233962301564917945138836955728106532035,29856905399157844463046439606856901,116206206240139329057410025109597350391077253374878795681240039648046326063806839902571588013546122440,23372122954732139745694154737533679766850251981,4575714141275981034693186759887,2177973983284185192088931761632634967272656,3248500954916242623680628403410,204715715884220399208252957143729351892,30506011840787566422932642013621462,122767958414488364830527531790950214487136761667558432990517351467276185061404967672242127544615283929,40242826342711009753972723345042650,335780076639634884809451485262268049374319240375377756531594291648975115798417888156531687163735664437162732721933293960386686172,8043506417340595883953073800094952226378098052310841273565,346274035255706510375227125340631608542,9101173711790894839320313643439638257984538544729056605940228157021632601412724123025078418616472817033653471,13069792502519798120268104824161392190054643256384710520037,353595011656118440685056017081438383334,5659251085311169823853140559267914465578244381900023858734241353113554568838783456467088765598792669314781329994914311402,32359594575104810892237610817837604829026347796100426760298556798824499276823333547247,5138008103359584007849602789076565802549090678251856530366551362291619331979650354738714927824813074382171378,18172920292967625230271026468974731905516120967814116120582943459938657979563977848192015916245115619355986442313136294854655429306330355,265859879706664532434231938141869583605,172635677663016964913404714059555850749530986739219932376632716310645839534592762225867359432203468980138994852233999033473019133,25962603507745049890820435007548677,233962301535226727746971428355734252806,42090562382721712192303946048115227054482150836239208696762788763181458148607134229311633222456132528667789208840,29856945013238511299404872841342217,36031827495235017124487268183635737129640305982424500457759630674002770666602208328971583330851765550542876213059253233102090,571203541823821841363983599891055164960352041672419897031270674217216825232275392663315201022262287379724,571203541823821841363983599891055164960352041672419897026155329169241000308307437045511625528153867398467,2923872924840597328651607569360796778835268,212690515951475500046591039888205589829,30505942512518736718875538816249159,329669314667782341148691582941773868360,23729359560936695631058338083203205735375187276,32373003811553373743090387130625357,3169277632975053031883506986319,25962603507745049926866827702447441,571203541990708071649285041487101901769294968954008815594834220018400648604274059814956535156492501888497,172635677491535733695365563708136415517877975975098292849669150068402605634103677229100803622296916797304020260968234521108524543]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 561887429921902386008887760733767963911291635021561322401143786467928178645635781657942929415494758583378545151175515055976359646062355210807884911020141404651258608910911807622567399225018315657556763635723304474225848295974922786307082677897557787965688628681371434403271306252426016177301804498212765190409261364347753761158610674562480967733495699171253794871797075469014522556441012648296222275514728246862703318262589102527166771609778607842333232815085391792438375754443597131993440910714563856707584228739168027723708669053358815534484497715724445231829652624670751980753599575697978936585296620764868571938314735450278867619073920698111749522537373459945784184227065158741642432797803188209429948411408843128849495788714572677022511720509069941063412044727350835080838106146554703310750578827567726390853322627503021541244506315544307866931504532975117648491999873336208694058185413769281630258799247189802956556391166574689166939951888122369798887679861226576923869133503351796049845341800823797046578224855723010855676238655369430166826155096111520718818992621823619821072504289397526667964474745214514686169881297830423111243180581573116843722298642375483449481271415780592822417543062610860612964269398470292380517615334220384746639511196550834214761546567085502534440794158593718378384962669415346407655297554834267050957621074251141531084638600064360091034667416491041962683507065217076478554709569387716779760145466866864276945526433354674493413941728113716646596880189550195896144896181493502642184217936962564079614372034422875572964132126997695300719418551849988918120143998999975653895873938955585370594726564593302091614901474833195186460446861983618940072939585813142142015046512288060018642673587414766782992167172918781942237248702588700109612950588232330450808927045877848463948994174328813492427552723245018007979505253260869984378963245564924419008586983411511271909984059305172317348181200364891930546384857419779186191635119953651470779846088250884962694625381232728257572143814304343651048519651547841469357375713134794972373996726407121972045518684360639270737608447093605462986138854068408202406172726259147216905690233336698433821116846014692041962191919819772129733652001230656747702229997040329839403271772463694995283808658348895463265670828223710349718724408730062965083389625480942058329268006390847177320220636465018524129347538222274335226709358430198657354982641556030427080660354033273548770312600069460444339542658756547818010704037699542330459392116347475734816183979174567449904742555097906554909923393503454192834318731069666449424321889820514723279224519586968504363168179141502731386544183301983111749441585467679297353061561309881585621091418754763682833638653936475174407214165524041493708794924454466725492805196355294640897387482674480110344505904746472318955031606628829500385252559258274049775522083246079668662278729449417118276049916671660806334022089088173479639884708149145491466080232876256037898868245114492393556696727653483302168845316813482315372874324834016733828670166817611612010760068208962841672374319282878509959762930010166237907124429)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8511596051213470717727893589303719475274563456660805598291089075345411889208589276245944959086212,3169263123504034410500541165189,134831242885678234066250264449675252565867868827316,122767958524497757726124415390565802849919297450890728975857442316051677131113608327179675925905256133,1005715116232685631293079084840610596380580873925986309864583334586807195144036248328995871574765709930485,1005715116232685631293079070011081100910003083453495438866064514769608632579718402524498936860363959939070,249905005610828590903251088968351657983]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 14299372564407581129539760895005475191356225753105369131629901077971220809164029887366266547953069637065925777824561072381525509470595229968878865237852630219787209702054589851041905458409231939044706064985656394314747148038832021197443646739510286875058483837482937464270865613373682042625046162145417565676805828827317687071587843142804489503787629707422122179291398459182826938709112711854356390651744804488186502501653309000595061558750054651750470866479783665858400464205108823567066499937723696765051105588436209916813996000562619441981127751610575598112047053765601047191787003101352758004059506886912483618994721196467750691922626549418174758736629631706954356781747780211981007503628405122116139014736560059511466214647792393042007904487940827897228675996660917952433053731650141800786710939958067592821368809840548767861732986291799740190175596159315282514997113905308048251327386887337283704880378125479577898048338936024107997407386460788190161100162867093954695220656527930415795742502527882643479037705789436252794019946102299646481867407299440032235824027046905220463422711334667145294852035396198135759446038964834891224019677458149831729803682444438446452529922130385439555619355361864343147586368996800736872940990357099177184087789190810320948729549111346687749142610282892188822581984987109127164916756223844463504256752487909097405649397714294314983962798371460497402378869311694243834294109764458824506408561579798239819510319857140548792097295088784448273957369514265581701498632270370114706674575495779505890737986789361373904614206420042730067770698451754203681196194323363050822018288906087291713433339232506912506850932661506752269385914030798485251150484992035975227735049117454555015841327535470595996766402234271055344650319339180169543982674728691294790479864268302988733697208998760530482474589425593770010961264444494039572356895885335033751078985244226178916179431172923085386544396610341474829131877201569864129583505153588989435905685586005482191919395192126961490762645818071536874805515527618050517604443318644055927068373089377472919058539412570112581678882413572004063341855272639635385665909409859538738490111390172532168278619191682149210866181198398318458456071178131800039744574934733203927141556128623605692558702430649165620827330294213933373713404895474595981940875410908755019633867952799441545191334286531528334610203971894188770559493349141023184443020417641703171241320660907613469777684566497310958788826985821068847012025987921276404707000674268897660161140677123802216665550078685185292904012887354543143976784590643278636928044738078861488781037554170485925023420869154337238186986668510846453263641253102436558300028782531848300964456011056630590689949114086980246108119621475303499632451782949604860366092)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [14986323062072480191177296800606177105703039239610684689435722938971151993544141641501425283477625,5376877839217897864166669666190950859875958670889938541963527808336610996616320526456235162431190134133568016800081358973,4446988934242293590981405945986,1595389806252153703421801825166832420255186735115382915,2836713455209229205919833761944804426297477,8238818232178461097339317280913130392662308179100981160015151000067599537539044674744342714502150538672582823,41944805526716185043048721537020179,817167953395217140468063136722080418298262433166373282,14986323062072480191177297573655710877247403911835780715777150314413113159906386781184672862941633,3763488853013401896058120712642,3723874771756197669667310645699,7716738483852169672025054631319820729435828684,14986323062072480191177297242371886231300342114967499326479928596759882495727832133383510120575438,200602340649638467309850074452056441200032125432274,69726093646439542282552598975014502183169994983325918666654956181673595290271181846783054379156091348,24345959485256276803247523928225460723989774159613112987785270768075594454310821409238,24345959485256276803247523928225493650525536996857682928151788241394815037729065251287,1782773906576925186282236260824,60127369418424751382601087378378793757772960367188635944896384509686569018525859503626220005307409886847342588377,40888108580341509579624531982559086496467237015321412773068959496889427553776733698405957180131251127282894483930,7339766774710519918403202527988502112267779412023313651456120440481971037526296753375563841188522488104071643,7339766774710052659008921799118505097384394576071023608324840140926841819094067587078025149413315646725403100,7339766774710052659008424475896920317661323211713040071967957998553312365971855477548598638104396211511472605,334955385490157646476284166001124036579059605629513013436980916198518190520539004451589322323290523598941444932481502,492563410275735563326268107805171291073217746331207909527936145654009828518617709591751683672562600217976189931860447,492563410275735563326268107805171291073213222871303452484769597416566310182484871361954265701738551395894200031621600,492563410275735563326268107805171291073217746331207912819748729318551407966327055752623274939295432982027313046729185,334955385490157646476284166001124036579059605629513013436980916198518190520539004451589322323290523598945844052734434,334955385490157646476284166001124036579059605629513013436980916198518190654359825811897522334302415881001928826663395,492563410275735563325400338625904492728870078538529670784518613261569262326728442237920583391606304769775684032770532,60127369418424751382601087378500240214454096641730043829499762549396768445661692486069696849198192105367948866021,492563410275735563326268209659954168662437460190519000775519191735071441649599817582337800737522319915805842260210150,60127369418424751382601099812006109279293976580382470491621600876653200452640953712709670047693128049137473925607,40888108580341509579624531982559086496467237015321412773068959496889382952286336799468478211624073266894162997736,492563410275735563326702086100697616900299003786405876865297434974348693332363538242475501518030136867179466850415081,492563410275735563326268209665425149221765288074214694998881303853055664040628015266961249346941744257229060369920490,3307908781126934531351048040939,1366734840804053956537292051786639048028652,3248500958310695756813893382637,34888101789465955160890588653892078,63885037550862884547224268766869048523095068658635781682151499833983381564588542594315612499282635305441256649199,454392716772978411588505006304684365925707565293111398649199180580138034640389939403804206877460498578038854737048048,45191318283739038639238790670103025,334955385490157646476284166001124036579059605629513013436980916198517825145129671725859771396037420282212603769500146,492563410275766923854387998312980509670340524537594865555632583779812509316427946944581955560033453748860255062831603,285804709201811064169026026941120459252,2069129481395296976457563914099343244440053,40888108580341509579624531982559086496467237015321412773068959496889382952286336880598116625492849155543530582518,265859798557219077198984157954478453239,37023169332942814727939001494553905112723882435367729966281834774541882220502960309522137349878795766895561866950367797948920,4679238939051051430736856342033162821105048457048599718970267120288930761489644032148093094916092434925597177,43055799326620563863919707113903650877494102642659124415727566877863650973026270026601791543285511390159817122875081868030458,291109219548633835284355632422542174456455419846937676514009164810684628168695743202969217169886783682541303712745981874081477115,35535793401932841019400216595935010331383439850111087102448710365924095032676598350976346512120706361104916568395069006131708,291109219548633835284355632429651239970631384502913594775817700813913245656947909847687544130174064373648419852347317594011841021,1592496034794521374705839555561611655323374260226961918,106868932620079419352670607130024780717246618116581300804137471]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 15482467485127664588839232438481118162566115345753960700081746917257810840549115380297252481838226393509699190994587972479713698613442305206950472313946923415432241545753049988581478792260558686086097313204339827184006992132777546797002514920500642554556308040568509573102740950294730854782002322008152929279121542287111763786150640783561053417685873266508413528903974991807155591115193969801099024831189578141949607355504829920889405220467234372895504800702310999369596018630170021287786901581613063767392091205236245826494885304172018384129805901568714145125268681006139016790162837086633765569598023884079537704661666854203679300690405285078610565793156637732118973092796282632664141500363174887141900530838162914235038324737299276903467793435846128540551122075355037259753253167702570644583366439726414880586763717776361477609005167801231919890662804781173299890597290535017960164269331724425525392139834511906416519978690224683446652040017675277833163088543100315058781159872081630657026656439433776761784744669638496865709627866171866413775941717862828155119578233112809349770015456284144831068220555575432167816462259822717602342568052721733262430624832236518127908059578256717521360398671591466308986509739853627456538029305070482729686094423844712494111137018340860953872715333344541268115130026980357599767566630756086560326882687258215991018101494215814016584567031032899990988394517087249818867806225994762414292276517445592552306940716345493544169018618126378247496668087993671524670640829554665259693477901287609279008020955346758110537173225441696706523492358513720038050950511061602347666674110401281477145586276782212684395974186069109663043982286332589785660833333139312461830696830919631113970275142117679887643511002249522564006572851010891867706207472871829022090166760786101374858536914489987794008324773443788733145861464271877371325940452909967596531714349719664250463718794839782308916301314486271197847287852317099500597458789621670076946747402186825293861494440690300614443191572610011381531487046179650173160487263645271258111528414194764706786609281710479554913051615889729538868808234132911068881118357836170146331403657010411554749594037448075970374923612180465864854266332573449231315377060268097488342851778883543428403998590406870937583279970883982231467597883725243301228187598586456945812638855558921415670907101444575873614024692578947359111126119965260650867603190792268362200329098007870481944977094691304193482377800072613767456841222120551985520151604519828683238933825495964060817368522890001580153547179851357423541061120707783260055903463750218997716429087933467491201601379617240578820661318459113238946554869224436405355751831403479837710711196578954250338671595793659465111306628157550986902307491812787575244484482478751805361109395363822507135349893959335300691840359173250630967265312137712534090885727548879751692630705410901830080989759725448596755621367523780204912772087349114915280111124660225468568833042590875235704390710047759007880)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [12357672544495327800068937168793974137527825588062102938859481461752729294526125977513925295658735867211254800035401533178791413476864513,20989287219498662785483556035788017549946665207868835681980862279126063347456652148702214716698308861943559743123763192744354438321385986,14901746715724326404118235669012776789259987763764287040464166063282658853528691473418065704585216822376089680770007788776804490024169987,60127369418424751382495158026346745612780506103712320042793929505564790370948381873356663138596595907816375562757,5120215518397971807012783370758,8117961297425506150282801121962150571137937927,1604522732972379404910312231926406063919266147078844936,194385427414638031679541371719454257294722452238857,13045140875029374798484305082774357634208591039483286794762,34014232583082358616608751840467900200392389016911309017167114818950377995,122074745675851534099091311938648723455350643373973507874371197575584941788797884684755140500479801209326253144340002229160151092080496718348,492563410275735563326268107805171291073217746331207909527735278398477454734174964330209038347247324843753340827447855,42269779679792558284298376375841330,3560994518423807360879538063397786083517789762829342108182324481914068710600474928506079112704144633934765775684420874854,397747368002151592428155606,3560994518423807360879538063397786083517789762829342108182324481914068710600474928506079112704144633934765795475630174938,1829385139413144554587072363355246228723515532179038658369079389385878154503677808558586573652,690804753455907026010715166193072904869354271062799348727362420591102191102902639106181164335514376514452886086857557,690814674268660633940849313641557368741573061610960463902091242514310274804853899240150976512917210942709257652515674,1229707635402465072301351759325985928733805210088336212493420935797252738379743779421660248245192733340511,719027789233926692341058658255923927673182606934963298477738932443420509954703460747338633303968496857955,74707121772284708061281945915909632415114932545867443564481869991026561236698075246948365409743980837439874904932,87771946927969566936164379756683928409075986464654173601460579954696908313327803672979226795605865357,44707944968897540329858041494455803546274114512653242665218961608483867163435525328317468569110237345951278285579011034821520,30506011840787271275027462660731821,69726994851540752119626904283576069941449223836965319461200601705229614196396764236612646024616457148,74708332748519491807058487061597894587927769707716943411554848316225214861998680102930200302940887922966330979263,74558026023221966613972750048460257167864582660183818102155317380521032870915585517121707547662822401132550271939,30506011840787566422932644429542340,719027789233926692341058598966754741527150481118520555916168447792045254471449764323605277781783469994980,9391292862491784022042909368716232425815562353814608401160046945714438439160400849905375092348151020612609951587000993792960147922873509199025910783]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 5996803158379236125730438665349834462923392720244515403657588253566201572829636056518078532701736623509236201762251740468464130818319164449772510737765106885912744913643475569784926795131861781203287484462696793438892378709674803116525969419545813130293479741080656016537649075988211553370905023278621388488696856342514452214482132105892961279237262809214798545059588317529741316038946309845463396266656227781622766063389659702792027936726400766337514555488235240908593105778667540324444769161247850000564005521476825265174078645802997450176056959961692526344240416594762389567808770605327931893158430107655516764196222454945164499752743864112250492575449018334792320526312921745599059236898166713455319608534554070169194188863997714939457126006685165786371011572318419050565610457886794090386708634969352231339654691610023604660290072928748811481641824963813958408797740897836283535550203643460847967011149450961256738445591583439070522753258651843208993367328175935723086523540705624149137777237268218594597910908804951581978978750649035042353796464405504291285478290232621730951003631430454090355605487325377830696500253087309147329920880496879318979257343812633726621216619007721602626382286174421606194604345818985241924053111940022008995524631260696784229588843970488001049278745679385174904698275717223737932935625008850445111218419537849284289509725143035614122495437993665673895345618432876358978724272784661971014091618837251112577365748257173396788805228840328060632246184022574155825728493734705295715953817963665442676681596311795353113914378787636449293340902170979764637991668121785311352204729213414032898880308752752942879618418742219160116348991781349039343644809628886516777351002718414027536886588162074424901899014240970950303011850575437626294373726207551496192977419611793009098940182114883155703795886024366420998185311023541889744666110701271429130490683283040089589834827821006622374468598554434238221500984356436151955267207220160122231092533165574532632010042864272966055094898521592932470160496180017185809012671930247627107757434548901532453521708495758452371046617512326877329148994740668734681182110831773667003061659348500751898846802109873477320224805388535829122081497573775740608741718266329584278095149933184023942879048730734476509438706511073719019972122836680545181039340187417810582790093276182313050682412221485015763740338898844441631946193377048178975274474547611378871503863036056192251436421674986643864813001312281171213845803168621624778051110384158871731381873326243219515855327394415938092583606790178010145683742115775201674659494320055416097077265648978335155714263740831144443194174551734022714424080274053755422091001664655827611352316614980470462904742839272353587597936613074212099838612039748991555758675305190046024004837323056321079467827662347131106033241665950329922092658646647832258638557647667165227573375814162409632006)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [26287161677905389708484789324067870,21905774932366479032794878293685285,571203542291081248577970007833282669377432180561273073219756950419506820100120182482937709147333383533686,2341300877963919657615828588600906279728273,1307903929471516116502350267122445419494339623400558978206227434351156541764263611775636845785,28559851261624356414425221307577562,38483200975581104354310526103685536374807308460095494674203765195168863293260612796717656740321429515676262970587,4697656369089490277625796764933106590779574444124293202324452691142243888221280880337889323694016328124970204,4679299414620748569276005889038518284125578781581912535509917585150625782868059008412350785379085201040323805,4035080688893186631744244718726882333220189367981686341502239175157911269524943311541565254739815430453993549059732911326,573444380992369418655492769155064001309997655804342464146231876530304090271946498110628796695622478574815,4697656369089490277625796643501473106869250872914269713235166311166637163723072407684217236422860189456250080,4697656369089490277625796643516300826892417329458097384222876927009577944218498108342533956624880255318996193,573444380992369418655492709868609023539289774265127897641079902781524834402316064644678226666712796869858,4697656369089490277625796582807897944948811804773561816586867188230796631078355812778122337166721730237019363,573444380992369418655492709868608802629471974091769529285178885020028078465009821724436614284960277312740,74556815046991010690598234181924796724792194024513007145159092773552450273903244776257159401763790497550969189605,4679299418448537588337302941104306353668739159727472737030610454962924667534438559576655660458614626256532710,610795732615291782129294228395552233335741733148953659846368161869638667115279766986405882816232861189905112769869031,69726994851540752787486043087067430330726799699248350781675173297359442888619706931976007428855674088,571203542291081248576330880962704878861492934276505219881734705491032586332414471858110651475764852143337,281815159004974888111431009471082804460,12721091906644536019589737249457655234905514980112673900092483755755655828620362460889177064161145536783706158850983481858225410377102584,5138008103359584007849602789076565802549090678251856530366551362826853561597084565994239264421284660585280777,13364630300459275581077350427249839229243026060363548603745,43567457716127400073773138435028322,21905943300676663765053902180955514,28559851261625537006045940597929360,1340496505092867893882645398136995470071163117699213958216405681540826642560476999074571204063,233962301564951795799764034488533235168,81921844586565923737435837676347186236300481666617942261050137744187223176635314048554772608860308625502884705761,233962301564951795799655928293380371938,42090562382721712192303946048115227054482150836239208696762788763181458148607134229390867431518082423862566434275,4287430837577995073859285831052322200776641431844624632030219003368989901882742768414657013302409286092789567490279716325,69726994851540752119626904283576069920056459339210596840682436360916031889940354649908875266657203690,8511596051213470717727893589303719472663142009180980836635264735414171017157946639635146539644405,69726994908585222037794748332548981283443076172322395704797990727279682821426370623453474512200381943,69726994908579253976521364968737935374910212861668312227791226639235282702638860182596663369263068670,3248520301271401542474908448255]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1075096909236549560593886549744025772978151054531119665505034151626021742255842655222600630343870816949749025668510792378044244720151401062906377516160215266236591078930400041658814677317914002201909435148473690019017758162861143813613350266384913945173622775627642063595154964060806541776044352737600272324448900872272126550619202907799998549982166980788213528402747182685300743621612420395040472744679126746148841385336380749372570934844829889904665690656750575406247626968893544068355032055272077053653032823677868124582520794382535930387038176823950863354160927291773255018438623397596647286929203645683781641275557214842736749562268634609368745715321067561159645830789633044287909562380714278663393397410602130682991236775171257578910351988064164075727253567509432260661448380735181394471613944596034653336611306986208492270351257322332806716139669260254170008086326454587361028920302886161884862785733947007812392095104568527890585910362989178040973528524969921370353391285541496225643661531466753809844465581496164328739305185112689817624011530553731601364192828639040822776857776056951221845004692062423256886446832387313041694179379714933140459457962996099647301223355243842998816769133847838749848539165897147030878401649987176646484582226037158218123117172682570737493115240083237590754394479789434561021642453534233847854268130820444655212395425634345395498582373367061776567872247853256235855407971313879880881079301060582745410352021375820255001323713310538233139545817753571824909091011004182598795891536085559549533507307533426313309287151316343994649341212996182078277958417532073212443737135057958748810015070795366111090419678006720433879953393114024096175013457491737662661028928279940316473194525068058423689556348373730164665195706572680143474160692566739661807935559377311033036441524196033083331838607178719617716533800980167843545388226199027401831563185049589314386671808648093702761943488725024210470289356448125767658374033978173606193291431560013140801214642127802843665755553792680385068462560557373045141676280979347513797557370124788779038451360090552580573840279150479800543159326879813060290632429363622084362388680643740432182039120669459188316550606100291177133757980578989567464171922337779647838078333375292024767225412854051369383802342943680794232834891887279019183733924466327748411506913321042879655070280440049989943868450990161720701856593317200006324924656176166591183874665749766307372021957379915327395701313741408866137625915653377637143993548469953088845315401424016178386909214207098790176068156176290847924958344661797190117969278073405775707628438468480692348166127767239454649736927308748869078719024947252730980640830888153764236039134459583408304131012751462364586743330488388710321810244329440969292070924224400823707096459409525017768246619868616560205865265533919704857677832554395024482543913299927121449333724240192652650142449736874431966559078604755970080287804547125845180334798736818441949)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8511596051213470717727893589303719472663142009180980836635262741328709169780696947114015767770644,1110983119115099470177266511064391052176524060937884689149699312772392254584427740758900573607782070203928,1110983119115099470177266511041774415841943872676812611002906336487334025704933390430316075557733106038304,60127369418424751382601096828066690820574675828256391915549646880760582305037287088385718360235891770136245417505,7798466497908066961330588654942512698349372032474554414773810314279409457789228731020404630457322764796802595,233962301564946962457776901598420678180,29856945022911245697636044987872806,23139743209830981442703682874771930149162355865347726381673218526783199402066320931851881601109696636274822297381209878148648,4679299414620748524453753650307523909919600245328025802692143236678170457616683656963837851573553965320746537,4952060006904763897976054527530,4679299414620748524453753650307523909919559802116613810740187289290202602763972157740651325243870198102079019,4679299414620748524453753650307523909919559802116613810740187289290202602763972137933610696677785799716091436,4679299414620748524453753650307523909919559802116613810740187289290202602763972157768457357198976592019306030,4679299414620748524453753650307523909919559802116613688134554420577068857969623421624345722555303724786497071,4679299414620748524453753650307523909919559802116613810740187289290180822698403815279331411302112209114609200,38332820804573171912325149903319235870061365209727187375654037394867572388794543208752052956363597493306803729969,571203541823821841363983599891055164785102514906813194352362064912095523862870966481305988657095689483826,571203541823821841363983599891055164785102514906813194352362064912095524187389520139732625363861116139059,80569084058888195798045196145911724911005333717553121458798869915183615961304052973155945594357005809188505499189,79967857157698094491705489113133654631997158985032591571897803426471370450874713211629238650770505021212330145334,9853441257835171035721450549817656552826828295981842520771034016071132757906415435700440262465579781059622455,9706657346411806458978358012518322988615848136675072528851828330350369693836752407983959075066531737120126520,9633265390700124170606811743868656206510358057021687532892225487489988161801920894125718481367007715150378553,9780049302123488747349904281167989770721338216328457524811431173210751225871583921842199668766055759089874490,9486481479276759593863719206569322642299377897714917540973019801769225097732257866409237293967959671210882619,9559873434988441882235265475218989424404867977368302536932622644629606629767089380267477887667483693180630588,9761701313195568175257017714005573075194965696415111275875410548392686584922183096752219008120061476097603133,4679299414620748524453753650307523909919600245328025802692143236678170457616196799905187697219041637745931838,38332820804573171912325149903319235870061033898939299935873629127370531827144801428477265047314981325588893120063,571203541823821841363983599891055164785102514906813209318870518706737752422978506939466561267967675446848,21073691100040983117110054163590871028431647503346132444830873809526760323704518625436863903487957787443838666610222651520577,44045426392708423376743270246092011992316049850090859542022932878531128327163592396891884580072536707140644403297318598719042,44045426392708423376743270246092011992316049850090859542022932878531128327163592396891884580072536707140644403312712298378819,69726994851540752119626904283576069920056459339210595013716072376964785617887136785447379617592751684,4679299414620748524453753650307523909919559802116613810740187289290197158246101402918195282684066891424708165,9780049302123488747349904281167989770721338216328457524811431173210751225871583921842200701927847872335820358,21073691100040983117110054163590871028431647503346132444830873809526760323705249376255529354784800353031278592633651423458887,79967857157698094491705489113133654631997158985032591572020403069009846128484539574460186840694700085534024382024,4679299414620748524453753650307523909919600245328025802692143236678170457616196770188580206684337647455942217,4679299414620748524453753650307523909919600245328025802692143236678170457616521288742238633411120803476518474,4679299414620748524453753650307523909919600245328025802692143236678170457616196869232248486853444426904221259,1552867664385147857097607308683835010339869674266804693616980079553447204034045231149164953063728380457987841551141139345156637570636,38332820804573171912325149903319235870061365209727187375654037394867572388789890342829620241809033401221328778829,9780049302123488747349904281167989770721338216328457524811431173210751225871583921842199668892165346091447886,4679299414620748524453753650307523909919559802116614031419545173442942202664305166114697042047151276894041679,571203541823821841363983599891055164785102514906813194352362064912095523862870966481305898580705095562832,9706657346411806458978358012518322988615848136675072528851828330350369693836752407983960108228323850366072401,69726994851540752119626904283576069920056459339210595013716072376964785627788238509987222637953267282,69726994851540752119626904283576069920056459339210595013716072376964785598077677567138096040374285907,11585384208419955494031746051414648473662019244211291890452710310831763314697862439089317439022975870007689075774046659506576971050104404,4679299414620748524453753650307523909919559802116613810740187289245595667849039928848110070033313980703946325,26940855378029255994623909269697426175236219194045356349177356826124507050621001247710508740617451424979632283584584170452566,80574019676875347253119256317438123626606398143288113186026820792780885244344194907451991695099917262233756874328,571203541823821841363983599891055164785102514906813194352362064912095523213804142557699906193932190594649,2572472058110471571912848408641463748587847595623307183206893775576997109826854907119394573547687750830526852270664037978,8511596051213470717727893589303719472663142009180980836635262741328709169780696839007833233143387,13993059674160443303804916788762484735459363541899489594357420506280649485867911740061680549422099585041308142352603165619631002061223516,12357672544495327800068937168793974137527825588062102938859485985102300186291033047920207813203063314038315870085371714084232977465849437,1508504949279305605266881000432726547002870989331924013562188616502784347532157806710957174762786791749245607232800270146869999547998,1508504949279214819344352681737545671084939646980237175153745295624112462710708737482915987366299081983505111415690679310716416144991,9633265390700124170606811743868656206510358057021687532937127203453485834508973160651713663485393130055906912,2572472058110471571912848408641463748587847595623307223651752098295147697995531987370686507152214646941484753971046364769,571203541823821841363983599891055164785102514906813206325715165453049240555829861994455388916147967604322,5376638963953664962981356231212403807655767803966169377688346298648819375874461962511216379403385828508379443761879561827,851172729022417140763947693520292401756145345408506033857009574487620531161824002595460734808111909549668,4679299414620748524453753650307523909919600245328025802722075521898173652042007973225937407050320808029304421,2562130941038199254198098023236966917791883158727410194978466312708621692779020325422840479221815783472032587364961070792981369435750,43962794396609642301874280832587915612337499286954214995723851688991394281653743220469482994814966227356294398814516607563367,44045426392708423376743270246092011992316049850090859542090336038016219128958046599123976550819229517241735344358398839862888,4679299414620748524453753650307523909919559802116613810740187289245601114360996323760758460948498030105048681,4679299414620748524453753650307523909919559802116613737180401327727537401563314606931756106746728964174231146,1552867664385147857097607308683835010339869674266804693612456619662455322249379571288196837388765644363440851555421567311539429553771,1191613929833443380768678920166695932030635460988172763162904177942823471281314179970996799509304371689068,9633265390700124170606811743868656206510358057021687532892225487489988161801920894125718481493117302151951981,571203541823821841363983599891055164785102514906813194352362243334395983768057292887564880722197223683694,43962794396609642301874282746565856025718571966575732291491066005408244837306231263628900158730461017374272260646034844268143,571203541823821841363983599891055164785102514906813236257268697930046655598620533322492033915466171922033,571203541823821841363983599891055164785102514906813236257268697930046655598600726281863377754677192013426,200602162134785855818984475857304608685577465378419,189560776374935399978628570110131651781938019248928574518667006171407969501727301073730614076290634844364554514330224238885189236,80120842698344637042997050995093593663800523449197900947831956832058796698872564305478219859017232039288223413882,434691713674781171982365486254612559023167695657878675315225156483650965649472037171152235437517655509614961778341499,3722385135804239147733033011647974325663396374881168577734240691697859186976527503170432190722595765935558853857785263741,38332820804573171912325149903319235870061033898939300337583614273865651954055304913258051435738977413504876787331,60279455907613826293013574683973597102862010536036500806578386673653199545852669083432748714522555038830757525128,4801684889536041860946850658223956013842193511183137164520509579818973624369342247834474115876885858331990510740881651637,13384332785131797629408170285799425871895816167591889959584793739637944982220024005120081099077558,13384332785131797629381030520979013019751010847843195111899217152712645537501712232762959296837559,60277676143723643841078583963668715049646558266023297903293587365312128004116577959566809831848413746975043860467,3550907604837640468865479745792710258958096796607337619040504436209944311721631308585680697819134262618547475050741741567]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 840290580153194693183307060406714364615002478283955544687918907206799089773308324280868124006586486167673578384809726835794099512691983089243886488553112200052063300857193135406596461175021377733493214207980030783758917641855414098142798597265972687123241733918397479187637965422296407870195894677750506108895921089895473134685173846958781582050522774395013673289051251872545362781621747705899180975315402018961011147147257400764686747669007622723625919273573818182667949357136424536889695352581628300503633294357651080295714629151420028318922055604731073850240152607269703811946117476161902819588686018005153837916928445786600097541421992259147906711607226749782410813100696906620343022014588226998519151194709675973672028893219112079862447377376034120807351299678218234323994821630076142742054578375226275848754435450223911830617052608659925494862656377918962177366148187275321018082567075723308948299077693911778068943461622958657379713529371899541893203444955819451353986552651025619606906799380485077750507254716980929942502299264205594324338796213922460256206403831486423702680454398668229404842822958488563296105923119183592744472175314139000969717411148997221393414855575775498098676073183159643864896594854863474015327908191574468350149502752240947572484111638334039122517519837438056981284601593449428972920485356276148996172811410361779924692125080907200054433816259211689578353156787227301616534633755476100219459838301913450672854175535134602208727005107418574194002354867701370330643282773150252560596735321357956992166185424433303943893079519987021800682876393101042661173468653822529069873438538583245164758093694415907929703317229566418322917218152372382858639213708163522630053281532037797981429931528366380697773567007593980027337590820499456298414181800928847701477162351375073234788043135702491017425718279086167371145337924404655913251955801988050407130320676149406560922308608958498450144720155307402444718884708756031421340634504407770362838785098988929984122801606059882096275615644054388665898395974933815015594696010093113934104097922244879538251651276280337011691411517898328077770161597327481869504298014631151926322866670533560855982379276759558552127794443261671950743005788862672903489466484687364256306312228141349012693592244266021209549343215923685930257959447856918354760564812550423250283744398362391634725476003106931793918569705432264083684236521763068231064478324323084814204477315835169301697671273541568922927634895660886659954107857463903772662001168165720091717991778827655171526364477658824996795805297653065127711955966500724779351655943940863786478546248138248633454019674717826461805176241475048720740635458762283031255892055404788527159003298364366951100175044188068879782078887466750678550768999758182344507773823279933874023730009355559378679519129286731667848621489948229975875764745282427733132765546161347173071429568456635620038391346975728779053442340248289839509497407730499913638724827516144797554548905209218213291234863442776764583465716012746817209153083117842647518649672686165806927135745802981197360586664886039797539130042508296221679765571329594842638928203290830959485357161490403965004365057223677782673550546081322256582523758495641)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [38332820804573171912325149903319235870061033898939300337583614273865339738178007613799054520269292740315300608059,81921844586565923737435837676832883106655881065046939915802056417867417122957610481021344458165189042471518189651,13384332785131797629381031404456488339944396119024384934749276347764191920297091251267838878529687,13384332785131797629381030520979013019751133465446127342671447848301012980243579655500617815800283,17757026065778250093798923234111669898560243916656063258963091374928449328101300969550637328087546,893377251476233553091472107652586302444023361837220004816145570145570590838153835339734447711657338580966149797947339612772729809604681893085949765020137983]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 590589720956234349127271255715062441987335558957367803786439459793772564696576811538465543828301034363160530502591181318821456370799487916738709424646749225068545235956818243671594036383319034916981486618962560784428007012658251638616627136565227229456524605369798213675570101959573894151157705515524204706366099403112152044544419224788836736857001891277235374718556223291119893154989485152828182249959248315818832697726472478145064457344661972023577369392009647725465479302006233548147524094924000174005965460994216015089178831542921335075167860534046003924843568788759335656620312115949268704883623258845299279128067358398134051705602373257244213184679700096749583648753039446045233946130508885567493015024853069255050347741200272109486442619187927935371776973773185360521482469209063378800843013590418657379918283637711859379685985152358856469318955682867410473382389337472345339827843251883551998283740357285870837035563223633374950456880952883125501096702420088912568282792439840606322751667367691954255460502693009623524354400636030221291825786891894817037563127733340539521237616967162236081821924530862980528145064181205029301669921049439908581620717753179375095757974967545783895000601542791878834083841762219131754291812928249870093489333580913010851440674457170256818472849344369984337089157311118217238392949305449963733621916596374153869234199379368986648763442125752103554179402336836524740624751573485615469305446169735336455950542592638002834465352183417877061790023040908082918087125734268219343809238875163826854836069506771420881572043300327087017011272647724066465813427233274673478006551167839715252001852505464143016791636360614008278391425667655421195370282339572261824047858429136439253433915422927695448261178387054858624002409115504398691638400427028447396007969716703311956295218079395645789012919260665864334615346532505589428837392762449217974825333572032662031435485423788579771411367359003903435577908483734418548886356504910955490234484381281535720530044737810445654119711811732643435384994132534407596432094721617914183230087683194729353216838707176538302424719142427646711284042434312879289785331167127273957909505675510316410910345936596492841264469103908755342639054886078844985246022861480763471079099769671360234913835818774850071317505593704187994899868741985519440353102752214733383596229376139854265223031010751437944154074515229977651377086699698128665300103415663493056503860164210299836136664743457225841171036796959598471875615341346931100946734188667366128781561861468531862621635170617313953128970807911952350245574550791612608889706729176677641426774964641076385896216300935329314739270948303523121274004976891299893107039260117104135042834706505679902430537860721454354088083431721855540219078473325045900435405)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1633829685685033890305301577267945925262574566387108778308009906247857549726397484764980427285,4679299414620748524453753650307523909919600245328025802692143236678170457615953401086423562800835680943585815,74648442579271495390010892166874378403284752832850799070156724311201378381284441456213886562704931699,9112358713289977464600938985214157519932220804791357308368740760644699509434135919947982320024436,55317554208903940931777500769232773192661994951690866208929551473208483636450465446466005421030838526756505369481,1113227785304947971105146489011847879715942990852544393185057757594994520232413362497244980194405892865013,40290967943607502027766,78916040353381660597089747448940663768756798126358406088552428856377962930256288219502807962211546477299396361215]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 234545164941195925681654824558714282041204665655442717855393847869472818316721613936598895255108447549665277359533101029719763344688509538548674300061871272530246041556918596957633243841776993376999451553416860036014936460731089091695879114028854439261626290764526880012426020945907153020771332447607254082250930097006843000301443546858545581465218818226291317090568619416110258700596326221527678845510173779819922854336497045814136378023078977076885275397967906085235248581982788447055331985787958858379142612464211801952826189361815775066826142373049481599110853177514813905483819375813490974339127181159640204497591428707787476411004510410386905809414753431811425387522461684535336401251719458395661759178047490058409643754371877091157102909949564448297493399076779413186765360287593642549602814451900372302919061879453242560174767816370015562315261306296929898920615254407297540107229965994987980999701256759872649988309495702847025439343757126572838900780112002229292969359245424611253140926807698483347477153042597542855407187968618402442745906663969822351564379546380351596474603428144628577855717715341235069937677281428978041026013875565826956457291013740553626011996990301082699588467795414282115420664615837642845922503221788340193779094774387765403446952204908674985865760204293769788999183881356784145163298509366912947548287109195627434914875197797441409660758853514600123139663763614055576012053456280858720267655278432285818348233121087320456846805732979159141963214926776445630369111211355810508912529521235949001763492734216394705676745198044174938758293827974963506093318614315459267206669482368940667447634583965281709525541577788736554814421556588024781658141863760025435856747513442305081966205030400414371251333070836126717994972461439884987256430639545895748180288740852894392829251285708016020297900918348745843115298284290207414644926181020030037723427113398183005366805647846101278870577199054532322201187672068234444628266065469789283994183267730794903645499104549047513833761212180046867738722937295707291288830723212697227461396301994717807206233521187115401993673351749794451184765643138440298356648229287675589486827728061082480858587642777788212716517395362536489669364351429753275761926516655558695699242142656025926501571033134509240683693987475196051097173214136382061052650296910061623467949179606883436187671651925231859749015146544304674720422629939142209543022575501383686360193031348504643563707233344932288975296537315740109134055280006277085249162826893044712952606630931164844240159477260527855467638378683557292506877729711397889123045778755070942953985203335931606476802843320678659912540497980251342979883147496791260639679253404999539396555488921554305906434921634056157442847185045112835088712627724547348349915792209630450533941068711336)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [63885037550862884547216108189336395052705518785173110966119731008514457963060696063850621832196084892885605006364,2308629782568754283409138409910422914481182,38332820804573171912325149903319235881821830556716759420422262429555462812714254568059156768740652085107014876212,38332820804573172780106553376118509721005450389826178582478100938306374902576949073355486501154707893340053027893,38332820804573172780106553376118509716481990485369135415929863494788038769738719275937515677105885811350152789046,38332820804573172780106553376118509721005450389829470395061765479885822611923109944946753233987471944463167896631,4679299414620748524453753650307523911355203925380463796438264456732844581629914589885016249197544902970424376,38332820804573171912337374109320165373337657711587435164945708497740183013309595242255205544859259692834153937977,38332820804573171912325149903319235881821830556716759420422262429190087403381528838508229515637335356265851894842,571203542291081248575663021823901718771446684814055495836154443817834043145367551504471236120291129277499,38332820835933700899997061185337106843783656776782206278916226740987172712814301903627373972008238777405183999036,571203541823821854294934151826886835386610732524012364555854888688615610916201253965779460913449750608957,315254382391960406871012472176279580024066686024602704333930563149360123628944932744390239600068835394842852314954814,38332820804573172780106553376118509716481990525809054412172419965954075286403923610655038953279524492427061738559,38332820804573172780208408158996098940719309700917426165524181999919505884684939659472551460874405722992381377600,571203541823821853797610930242107112315246374540476007673712515159162488704091724539268151994014536678465,4337686864567135335119092201536043560711153178568740529247462818128360868068611449922112550847316699010316953029053627458,35534330794535626094353679066618604787591017642404354973460711669166681492434221487075448897779081875235840534126303075482691,4679299414620748630396534199081378476503328329481801514952005428649409706977560038975689043049251519938542660,4679299414620748524453753650307523911355203925380463796438264456688243091233015652406047742019684514238938181,38332820804573173214084848902444336802262905587793515943767421277171188648405599797173331968691357096616971582534,38332820804573172780208413629976658268547193396611649527636299984141896912882624282921160880298747146210491087943,172635677582321656223684258889012333449220327479796669447724648430356085897467777211097842134861264264788469796727071908057693256,172635677491535733695365563708136415517877975792958261004403769758471264448398549169910445647151498524292652687136235754474290249,4679299414620748626310028740543341463534318141053801724660138159594282263920366699056269792034049367463803978,312758719854154715055401731088431750124315495273210074967201490320192757365186469347876794373964315863055782835758967600923655243,4679299414620748524453753650307523911355203925380463796438264456688243091233096782044461610795573163606522956,1952185577452966537931271774618546675086950631164613545688480422675776729029765037239648401026480336923402156481846516290388590967885,4679299414620748524454748539717711963032851659331352687280634340239328014405720685968779946517110198840179790,38332820804573172780106553376118509721005450389826178381610845405932590459831687530710161185879333670490948615247,4679299414620748630393550259662919757202576203403225442998009536031262103310935715024001585812972518710033488,523346227616668750210861156775255982251017764289085687654015591277440113980236088575012166442093213372822323015564369,1252389994361172439335977674201381329812562,38332820804573171912325149903319235881821830556716759420422262429555462812712260320338053114459377590649525222483,4679299418448537588331831656936262442813819095393753105922239316676224651290910654618075661814472269382139079,102809295660852773916225332568117507891071626393990165493070872118987304796881332243518334632342961398,8511596051213470895592684730996385200257063147153016461222994703707521907807603371765440186531103,4679299414620748524453753650307523909919559802116614031434511681896676951207629288937084888102155119732309281,247185130798558937219120411842117872986269312158519481232407324343303797488714205228023074,38332820804573171912325149903319235881821830556716759420422262429555462812713589954061264310804200192571722546483,69726994900431110071183422433357447445100251879088823399669485946504389389566949914894010574388182324,362233777308136082735086428895001853238,4679299414620748524454748539717707439572987635625365019570370193104277859735712266597751848519140552166456634,314022468287942000014248877537225182353283891431954587237819029212488951797411589302905217849054137718570652843228475,1113222863857220233401111175938889560881748183463628176082805523661379037404857784193489790368234772479323,29937955790064024389307007064554846,42090562382721712192303946048115227054482150836239208696762788764277584376604646641707227560581525362039536598368,42725755523928082408902929747801775947342240572275837097532927633628899613338553320133248258275722139395674304315339772640691,9119803909650288925109600327592490626631762034238870230376460636191589871241468566276411574039871666912345542,22313211418729000686199054494514664057958035151343552900151362676943152807347271367753441569718071596136761093638175947079115,26287042835661618311978394444742092,9119521700718348152021902753291383282743281118934644669282791627950618793655239144914851129191985946898316798,249905249039367586058801637076544175615]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 2500345499522414984408542196546318935276248187064396294088221567948425600582313217165316471707788042198371254354782972022758325777451452903561239306720867178649885763197483075963914141755425924723786695618484563462613063560912874884767652850550504064982994082087873124279740866627738602403937293326277298510354621476737191359715715397152059673499505491786146409520961157380372342410550427278221263413732318981801278286879756586312762043396683293563221147315999175920130517815816571995706802479999011115841738278832600290922152476651272796381585780379878655998563125010836606596873025654072822862284842150620741797327142426219710228605627347470788426061738845368639735590945757015791773243013400598131088341727235770766186051034484774010113830062706600634688120127200486162514596139789122740750594001642160823257890330342200865443706522908031142987832380277794403319004957568825008460437893050447214003819904315554643256600873561656421715985035139016468663959396430283630837656116550598400900960055053617078264727142170081022616922730481372889834651088537641265052423697401657241319727376075601215918600640403163814527876151737650837418806651719923001186538750131612651205749433506134676916301210615230376210343310349578961230582414562350892283596861998103247813458277996788089994213363620926718159816002412737709200404799224403537107261194700834900543284443618007855239584507709161070308399679277759609219131205544521272293232301902110139744233691380136610491270124443665818097148204793536646887931216102200970166741766563334794136943832110893900325518913048445578241905494858284955400265241279698080276414275335122453101162983285179905717475069144986599436241467438754935958493248137677912486178778034654819325085982291919925489367703818217217179386671110749427338475491065114494463809508016661345964373134427954638623030590432791793337108322453463426858262799429138011389109071345419003766600739886021361728704179555091852602087281377249701103686337482273812534691808970565654558208808661749230599362822133287710029125198026892126033079062589951344102527297580015617993395742704414770580838807660372342031524557317888067006656595544577394991873891771144631976182564167872227546445435336906781563566241030890414535541856375443938850499695720183940281852407738190602559891708531121385133110914711634617218568981742276432949444296820756134038234073546943669363980550452375169256710219656256863397415828298586969812934671765201501147204905068305692745612874801761366251837565924008655603367349995982414194416966500991671583971306907082468760457225872193777346723088438766685650889949873044351758816627974309916799333761065184503825180289369848169545870757910604510950134014229918514904324230043206034062142580642156137490827763301274997845840902650027664849939217251431970352377471748465626124720058189379885923635977852264894780350459234643628309557776391679740294539365473850125492984818549320495238362669273894161476101420141179315833650158282258833649379074545213264600942420631820149581999114689)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [69726994851540753758820481962484487959208227354885420546610512344176349759254962012388689402904297104,571203541823821841364105046352259761112408648012671240559453808675905174367723808141346045720442341277336,29089035098831153174748394108135727856032097161226598167254845672764523606358994004969747761141391897305293152010838871228063,135891462873195829272359428753271531042038314109815776597788869122692963794716170570633514118495190895,571203542291081248575663021823901166591272692490825998846175973404483241762574220560196491769747876200311,1113222863857244679325403983030105249030818172287979229436227720660570350317043424642963061011690670899108,30506011845625926320829730280685477,5013510074847693442560992597649480262828256681989822833173964516704252312266456859081734768192015536107197604267244503026,502211616725231443858894947456789993182341848314256208260404717292477536762603155791903271129451880205914945571827019680184347822225509128843248054151152673195999477759]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 3062860950398161379808912696706064992621737847883884457324466127930941993365281244034698113268056278024179162311115037652871964608642668584884001135960867163505823159252675137746645274126273108536178942977438571949541272919906394431860445479091116442209737542287001781085785555512996063883564750445580342009899482882709363741857768336942132931362473721117017109617427853456649462826695859509193196690898538781167109316037841434270370478279435455427998833520794691477418424808674633376326635091494202038750441959823093817738877560437359547524798889272970929508108082438534803875490274174863029332344377882087757603870646532786755444018617210063202686330666043937035925157887617603828908051947507912602378385996389011514176118532403745236257541369576408282446242858465869662539860101079561012111150379573687946061189260621887128689286391603599870772819437402930218597774165555909605099082184553022799122978235155167069781512540325921462171986570170642144093037679170249069220269739352181614436512682946710039862940871697758391413483027576641179491348193260033141614299469574655235979093772125867204631936240435738664108909678205938514244130758470498587314844083576018446346650952447077869519774615131233607562556897673391007821976047754108412959688039825736407729459354909771578825645840810752549132407602267551288246470157165550857161550673722810824772891606533237840927702654857501813410071690888680464392151103112116261994641212786750365075052547247201990950992903100347554164929452091069905043972020693732309331771852879450074868465033375343532284555331257252184024616990803657092180367827371611597273853129366865504649290270479290484270567444782565406842446816230784057125458839017489608666385901475007172713986045372905231501470851942628054536175883714982321771304841808140889107490914077719990787065478122666656823742273391118951361316864167824703418065146618360888160892195955659790693308554133145938353630454561504072020739105760150973544583086573534345098488198998115903548775366278721270317708347637817593567125769551636634555550096470160757674847709402819968076581984673956555915011975747657774776818716070078268492398065824675153991274299406534311950662028826885613877965079477082269051952159088041458474065657056155674019619233396579889829352227430053437615637067941084214376604744463205463374932765645358097102930772814422471451059943950440844069753263728525103558658498553725489738688517928286129299025917636186439094738557510213713420868239107486814658001175401430882720112688870874008264631293697046031495189843288671480140788035446620454230967909359294509111458344952107579486159223981205018753745099008431172461570553054474485049470561140445927728270055712806086850629102387455623078081710023786797572549424973640360230092308121254575610024076503251724324)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [38332820804573172746731755442531053269273134211527555479167724924509711072497922723707072202434738926363410022449,571203541823821841363983599891055164785102514906813194352362064912095523132674504143093224498143185453117,1916619174420065304151186032459043423764584,3560994518423807360879538063397786083517789762829342108182323477528724251564163350778813046086186704437193691724458868930,2024940593141255218868843149442546532184456497970968538430148872523898759280958132352192725301,38332820804573171912325149903319235881821830556716759420422262429190087403380864224510337057700883459332781490487,86383317097998951235527954462161175635308213525478500482695482,29857420399141067405472844320522556,4679299418448537588344763093192467563571237224615597990806946460100953485192845714825742074617597190203359551,38332820835930419923614364933743308392734850028314768748963727507762994255465245088552443847445681717935001944384,63885037550866712336182219482379341659305654049610103950057089413142918023483907225404940675899921746679826596222,7798685993987226812942371797673501228276433278942892513661933977859404647101049609801986842785902737418732025,951961242420475368740889490606557556137074246537587720644723159136250780534053154735889445450361031737855]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 586309772679771029592011921434810604909821257725239706641194102848276661227500602572616093046807597729967220316738201439442286040612814826090201978024335968241007081232652346097644018210607316942135704615732580524293849586197472513258518667015565163421347379802804576215895727811077180958000405431945687702075423661806857732188653670523530285048188157580698049573664292754304714023600240719434225570505418990672915988565108033479991555502310921593731219767390990296001993129618178183145259118083088581963704771900038399886215277532893582461077023977738841432345935294205931523321713958869730815885672067432374132810788126096550306082660792213631419748105751941175104587991710771856473424534924959978022232151071385996792618433590240819827045854161971783527798251829974839093363160032812309778918456166258685236636387831758831813351278555377789788894207781296445774386397523698111624591208051305509266101062739751146886163254753066751996861445606938528375233321369101202165783005881950217147787651383439726521022050958781129102679149804988009182487621546130415398290930404941667503833444104302030550239218652472450412203439024646410137580843249401195052764054204049657344527850559070952127907385425627625162255125775910071820057104928627921512706153439111653909538973060023051124506666251671999675047346344216981140814080118765645662153173788034968217880885062679334724952193095174996423086844176555866982461443422581081700578241568491926438436007139628433607002991893002410120327213746416616032653395615091335931997427633050587430136822961437383335000167313520880545753433143748492763732162538446021431856697803746261629721767825800193531869747083006081201211416899766865639635563096434636451063675382276835689094571450270789970337006854276199849530977118203931363273837225852343760238569587206919931857584777771721518421585280539695944745276726985015146613704806267760079687260408647980868965299893826771473707698479862098457826678229091775567550647190943146052730315395237980207876132562817918970722134586541968432716740085381722680609819905761651921824253551382556334740983551883166436131306392205929957021994335678006658811031634268214332201180331677547765245740179422357537572423578088952663341472682539771898717256137905244295619053869708650863436227807417509214344765259261737171227690669880170816051432920098887926565698712458290124472145347039198934480798201710347970394718101519808314339652572318680410894217499341008808529337480737131605818334106609801162124972623027212196120359518624883444710087985978144943663508713215825631944101379945536626845798072544470289449313812728566903805946625424751483919063984427704603113753366647850116650304722803386662808712130384252741945727851821902059581451951687308563783134774851735042726534017510117027367196717127643492076096469)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [312758719854154715957297131323958885221335816937292950301862674058023948303016456089899706880901745922841084209529869497131975247,14185327923602988850189588824012243094102654554509933600496100770477217145771580260023531907170942,573444380992426457156681745192300166429339985056936872592188461845514066101492742659173878676706537095808,573444380992426461633016165226098980599263645457527244153401503174954068344595180978691916203752369013377,573444380992426462627419782164067642025042442221765060190462775807944579554952202305235017987236877681283,4337686864567392224887236314879956929129328036228822849044021482686153157363214151409776415275903446390169802908113158788,64636571177354338969106843326219357005774456739236493169614103829979657073002509484755865516668757402378920116870,4697656369089957569621606997673811784753880462540377407563933307547460233300877938126598479623107259645674119,4679299418448837973751863350961441779343246850652421971142573221499030950726526239477057915886636445030531720,69726994908581740775139879826053893607706048769738653328661177127555890047138928773397634505202844299,69726994908579253976706650405467390525874301944848501757254787257040406892558349107755745309528015500,4679299418448837994123716116058380997093648633483080962552461490514906528151557597944067027005673923397403277,571203542291126067348460527882926033740821657083251033018018678115862209999570621871911880700851579372175,69726994908581740775139902442690228187894309498519839304718694351486479067911849985336945064940782224,571203541823821841364105046352259208932249468645495229592140196312141373979897925756778454418760864481937,94907467385465509508730921330054450371643637443614943956683118755724004218745775849056446557306028662482105279933874441240377040061681746583,11585384212481979188521294394324400130182869751339822653176400793204858658543293427127343936127388705327954680464105843465023032794399387,94907467468649665661844196013304205495619314541689646402180450739850599377048754736507912431863206470527737597917480323487839298850776007330,38332820826971440955009076946283059408548939057380260177108373207450466069647430401151585497949661570942084694696,157799550364090421091081465891542140416813997129506112550970252242615476503845022833484561259395904966735074713376842992338075757204912325292,571203541823821853797610930242107112247841568145051356050937961450141555286158710230913832486079794627246,162272925413387919993621623885606338923803895695416967644806685286517399003200126456591673061983764162084216482109543478089290306674348901043,69726994908579253976602890741634180966045395723279055924081893743955848546286599160925553675137565367,69726994851540754366060143493032950577743529240548370631133310871280804337822807121122358141531570872,1305153123558599692064260925842848833395939838993941179,34401264537855543892709534736859838,30505942510102213371373151262130879,379773929746221412131907309438184602147047617650204968089453943637688616547634863139794955871048382443758365520902574367341396758,172635677491535737603945961079417612363668393916327088237787864130416236379887341268828154288428673915633313799243419289267585817,315254382391973846160218618666724369315772054595428036573585667706706564590095390513527826873370977824305383720731420,1952185577452966537931271774618546675086950631164613545688480422675776729029765037235629182271832917169834628952015432596619731780398,4679299418448837973751863351020727329253662568737589233847505240445392964337519016232434160100419268545463100,29089035098830401641121906481502795072107440585515106668219794317129155625346616913135349680380350913856667032192550323733324,4679299414620748569273021281731274367433744473491878130861129564623959114542830368809208988399285565894280013,29089831969931223155396998799035913937509079817361589801528198717335022136944524098739013022811696499318209138205856819692462,8511596051213470717734226411084375964098536877167629250040090913610925896610039386435361158841312,4679299418448537588331831596227859560759785634096881322395359236781475733322059485121830179000230097660789732,4697656369089490277625796279243644216208164664247150990827406183211971339752018001253507138514920723441632229,35534330794536077124624228819417179256314022435203212305741143899511215655020161043444271402648079497388419450304271839511530,4679299418448537588337302576846478367633350125821256664580259433409033066239677328763303549037554709982987243,21073691100040983300610102239568813983466007611575756787444886638638746387349721736925159465032174937665100338493217002603505,217824813961115295859439800186848097003062700276307175529107266628847368139605234045926654434462457853926264338036190913455810145226801001163660266523647584506828420755726786479103]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 45345184309788972292428912216724032934171089704493039493874760919857304545521875719111411946951610668624680574561700250327155559007420567363792937158588295424857873010399882915304924766333995628723487121744198757716882462372639624788640391383243999972480918117097590190262668206263484742444630774175011074427658998727626529533772731143205899902671656377359942556155349900775818545287139014960612824808038498904653954297121917049952598216884818150672736905711364006330843758620665143861614534667109214330217690157969151243866704704291437189419029334439496320677871986834824555061640304120905917928805926133689136980767693029066479653576619400398204892538981399500915132107171406043843510647402897753362392552173211791583933160904952812961064875418322022351545174460247733251269066023637242257276027313180555743512610886257712041465735140639969181602870103459079180754444205190009350080251954540804966833359787867241619767072741268146220434917398585821024092118848131237593120971913976071277605381972469534466565641339023274598859827605160837566714075687642644132337367268940871671386407660110910412326276279925223069696004725502139290945507512898040176835118688876195370607082457184172844655516777396731460250154374995930754952001708463364229106918062331928705827866325833258838379515885045272490526676360077973974125384550580807053438651383573565948187073273676523768587534042557915811466841823657998048462203190860557802954623615921800245129095426209607004707461865455147337509126398832652571088519600072587747676937053841669826615008372573221441364303809847764066113511339568768940658443309311415471485449921631034625337129114599380802030473632830652724846689185817453420957833148824277636464806503945275994622468956520546865831366284497138267813082866776492350182484489282958389099091280057669686527603869802257749172215067589024614035751592687894877423098071024717612159543468536378819143816991857238049661805794839723674198953889186309808754991388119592987649325059550046786808305284399728569046672902707864419992690691193318831239336449703261773866346321130805365574655875422316039037814593563813281838393615569320079992643488934567256070082522544099651947842791144505561905449068535941630493417952231731196560673456511931668209536565982255390752997168637650545633965896688911348105766264287587417629390041780297195727089598758234867378410360833806637828183911181178076327072796666878355055498759325608579024822718755708335436997503584378046127281841739485420649857705321570365093360569108221823916981969941185225218175244752495403356693086788484454817099616463603853397228556720545293347581918769889556289126852442941324005119398165023042513113682458847858015004662239580183265062988060016553867226070978641013778844873439131894316967499166733088196746954269511534678667084727832418779317382192293770654125257065322178273619020496429718821017839236790326447191725228916273803848859743043002942749480492652431806347383439562441335575063724853081268622066250)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [571203541823821841364105046352259208932234656693925146790309824376418614660470594102760636719035444217215,8511596058176178463930830684660392501820094343465370144994046220609775702402787704908182519399882,65538411529140311147638193028948959601345434709378178361517764626504233651651290276662899524402055380009509569996,689911107585615237603811901197840440869364708362369813968012971521612197028365269931216369625265577510349,536890667246717428921452093590432880593377391473671898465025869212805622295379844130428920377058400384994736450160078,536890667246679352439414540120235720531252401394105308715613039260120649707964689319041805080081409485649394702337487,28559851256788653135971104265881040,454392716772978411588505006304684365925707565293111398649199303185773826535220642476859398281566865958930524152120785,1708137167255913489233998631440732999934004338610777538373708557895587095442860319831748113899567924391665246325397386442959698904531,1414231470010660730432434697897053515488559565597995280574010592039287152563073701222384973586152478421971587134387776144762667648471,314022468031063424306001267893295548054266290740393925328179312229715810103046850902002743699812673627877538749597146,23139531379716811434888948629555627857742751751345465982145914728379779690379628189399893336627091047367940949485714539660767,4679299418448537588337302576787187388753909261639762583336451386354648325432844567341931151300350878939203041,104176327363842156368958146460066021244417357288298423265613960393015340097963606206976366115075245540,571203541823821841363983599891055164785102514906813194352362064912095523781790845668270632080518624167398,69726994851540754608982683345783343280761570109974906274665477101021456447481661763003471075746104807,571203541957333274215024391434585420996118671753490467840021439270886908690194729232474230442225343514088,69726994900433099546565525694337955471820388961395718480927866942995759601188343859554233371100038633,1683021522992006736202524197845065525617780408905791050150596330046522833077135424188395994909541280064100843902798244232461124250476598354101738,69446386386874329200802720382317521754286150783184396607082338615214409247473465585876704697333323882222703461867,4679299414620748630384100571765852432027183707137884706206737147095857593209222289342665526271243794537104876,4679299418448837973751862500962275657690532732255466819648359250782702497992513280861747888261954682728072685,4496472678215778937246222435823,529502791084855387587178961544705849825815450742716440527376405311725753696913653309258342688738063578668477249078768,4679299414620748524454748539717707439572987627396636980385294082859512879636606474039717454184368245007566321,25078498226093043225717770791787609962111146742566949585702200391415651142259623983173215148232564193710798945991021631053542085024138738,568904797281274504812975856858415916127162310409344519172510384767438711080193322639757014697132883072000121714623987,38180561970427494574329830244383759800117152075547546038864661879913520328659213534167053810400325656700602889070349215974901,4679299416808099544759991676721181247561005273285354232851903759219204491132948092101656178460084161105479158,529502791084886744834923248306173114584387831444971039369162986987537734517354590546777964096337646662006640820209143,157799550364090421091081465891541901870559939894214498376306849118152238555649175343112354842163880457496208881003428267655986954838837675512,172635677491535737603725758333705154567645035278763014864884680349354439438005645597348629841640110191309091904617613582057719289,568904797281274504812975873154703483969439472340776161514797320239322530106828446211440453055632063815658120530740730,529502791084855387587279085937014642485927717385193138282748407086211221795504920884625009238384031104450803596903931,571203541823821841363983599891055164785102514906813194352362064912095523781731424546384933842716897428989,463011905628471061164202376285324550179798912455884957341552995328955942948799360491556798340724640562113083431044607]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1122687743269701991225534155184836716435663447286979173118558071623781086492896360215958400869923484067237428404569199416955878339466056252818913084006485954833043292197441667699104293229687435088880072763261636709612082850666426358943344939651449397935492364291845008340980976247708103341327083019526128942217122006252263978947734827105912074388013136029906875672764424478343195797332855419252794205345298979130549579757388150681928169609611577898928488066780836792840592508522932294592546557978591402173894171470009651357311753362976060856644842234675669345068704772753880198956441727458590504802445892082246766392968179382051651652227380621840517448952310057684998390913963798656819487768065907027649617587697644170094630227111560225774065753534853907556280511567528073305380538289706909168692745995039883047775812441058985556731202510418626713422996707084690364365536628983340002529741813469861895593720842402288576807864979074581381762353588859728333629419724312419349064595080744237047375179288836625570868258623380548197670745113535269161455942099071169624676771968535902800754904718312388896231650225322982523824293864222709141798593613686014126698991659380988409455069651581653893408871593781479542921334587807738455694828360012814898906954689828298077777813979905968650863477101956951735920673331568915360978448000330502808454846458438741728034670476448973185941335755415520340237433891831345114969717734012524135811849313080447988012842280314177207042804811441064355256764494922856768977444366120371170328387719085823112383209527575179928562203354451864610494932210843241343095026512903795086533278626919380451271639689553399881392526374398622893989005104612612975193410035036424654861089117506715724369497395019697086914024959771609945976984359960852808324930828135868355825153380424133213577099284561950340741031812114627868839878046987118801287918969140468933267603444893542216829306153047624897611625535141692207209144714390124679389791127047153133888028758378124273063127898570648922015477133849935353860020472408985605625364078902155739304410013180499648346845572902558032258052023180686797693469684895131808381214450066734724239514857488703108859796682998670034459950860778782461898229867030462690239469561687818023415971751016501197165096220886188774441381532720623030471749462000265108409804183888632087438276085030876581683148908671417479626274301335081799304124416828439502121174211784696323084571692948045646933385910731503541037341750235911883389107547259839511344122967202937886558020804569806904880654438256528171917236603353963586936369748985075158846686152570023009124928722932192640986446507023433026968240183056958627794769926726422618992182887347109863343717485423191132508194381381607751635137111693906949912115352597852616853286145729652157878040725240106752437508043538820434715730294509441313329588182407699517656524163537892892425977735356772293844414514905020391623028)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1916619174420085142627575365424933051057666,4679299414620748569273021281731269843973759128379982091519225934997800239315748250434022709279466627526673924,568904797281274504812975885371945138225937154687043354209487466870379948026116229438538846793052226460533886506092037,30506011845625926266757943423387154,1552867664385147857097607308683835010339869674266804693615170828159114138480355754119412122268138731479718927736187904598026984998515,69726994851540752119626904283576069943094728394286525503935401165941639995063824549198606273473529685,69726994851540752119626904283576069943094728394286525503355570887786964800420748907300479942606833617,4679299414620748524453753650307523909919559802116614031419545173442942196682373507179941637812490353621714900,31072455182968309738073379944902245174163748462572113969706415086594272519855752108327260271650230411077930884166228256081883,6752631129016594352028594478138614253713807663691414895366871621908669527335767641036231047006931534812923890,3712298222217962161054689577382337560529199619895806884813056995092199880798070334721370225270065350633216126913641302015]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 713288030671287904605451509940761311434945418176173643060827925129297413047551463589452429973267479226795880736014291973884377276351086259381163486843645273646368360252084705038097107230273587487923486208945800254608044695763468125020320506534734840956177635843589551286548501219437313002937955788628198955972667664447822358767821471951140918957084861524678404780438535732045606824385996405318954530498112444487660393114021204560147691979913368013888703964488641422279623144776514902092262513235815697302462358140600803328573239292947181524981073352446900574655277482359807812391961502590838290346485562053829807046735216706810988338046772826453968199267107572770824403460270674793921496970210680780312286475267822559082201196566186875171129976947324049155720768274342875874845658213026130723835460540014107036931641101619689472178946831565494245536099447828275978828311222894749978974840371198005956827475558244445052954974468820261431709747297083538245521200325150311922450040422175307987118644021693032103450673515505954353404600378101371246485600735802784557773771715588756911525192598099888195537344720249791270255687651545320096853705646774126735305989382866686127930991228248335194002665981311073483315510297341438342246754993972550339485717690962752098838810199023937984060911149117515095084165065422888003809164031589917715642106071762337397691802248663544885137477188516486182808651776688876050470029804373442036709220081135448698151821020976967752558652925685519259557253015530738319814369485721789304872928751154218718305811195922630312828179928912429657043067892797417703416994950696036471588799036459283794452303611096396534452448341667037191989115545563904808685977944208373040145510458150741340869570984591160734892906151419295074113059285524146577284783112788282754080921406143567716425606740668659851025479909626778592153240752069615941349050675711168153207276959497994233537400482322793012484394373880266242133428789570308615595241691709808426948773576738659841287281691629509503679587666216925847374217172884231671662603620976627350890690587146395935884183782274719373042666752111221888899407968166104619268726887200882782375938824589444085705527705051033865288090097579461196541484565674693293752878913292207214524098159432269534577328425355637858101400134204965415056486372281885624330237808252136710850064855146284643139648102483190618586319962109810151062194858661016222817523231917386278799682729249910756486526802394276373908356560367528063918101310309839122516901263713347090786430114039662390716699663024459008061993507491812074097660274926903571746059120178783666755599936076467179404141895127627659137097329004045893243429533197491040134935047454995566177325059009774223724750721043987820489940766437266908660964309355636783548043846273827036867401513)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [126832664776049118008135163624640099296914667027905297825265865643747316201446405895735704]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 409 s28 18432 (Replay.Compact.unpack 409 18432 5471349968495748907400214220149678842064819524739078013893122037109011021494588251911363830629175595788858953237766843922019475755332008003462939532405320352891118915803942261735352642357122033918744047687267049230470626798006056268405774819812419752237512414340433424584353857282413396350222671096528735154530054410279396587657174567033254105333060052074640202565984712549594746554914378694339271910653350127807117280353492319959789501958948570096130855502727420848081242124911845088557952729854242175377510539951582793982628179019829517225551781807170626810179255540729743986874733464130937454088086212589093197884459328302190972362479301801769779549430526882701218131709905990108903572575070612964694603091661321001614550482347595935600245611148857213522247622609698267419238744471855208022161387492498676039763565028779344338581617009468370069066480940487514344034262903245349843830960259537110875084142277461606121047805772589382691940025472846763510825968639469640222755436738839697106255217622267315599444753138167917370410673371358085967383059480414912919812001722812533422012506081510840239120720085853930878498160599242291770377399220884629615524710702088391337227429605397237365091245634543047471959781689051155595440745480724403841185301091479007813028060017280874351927689997585809124647463066421409376319143728309776082944540414462277005913110136351134138585092168765958628829954118345242263829292480959552667533210932926927947216196809853146745083214077730933527824553144248397133346892612589015081069055335058847858745342977506728730815558351550589806971596569757727689282532962372277382207599004798568354515707481410847171153958420027755328640601147141503480734744944898645223446471206468626082752794424630484189720414652212216276837920207821083907745164838300961701442465099224086719888614892677161830028840678768682315368238557709159426374754850429405910479499885856566514727075165545318693340797623713901910736728172646988378643726965984538181083295055805770502535925863132281946454263631594749305224607157830555077705711829150623066571408989375867454303852182984149525847868938569944503739163714017077354275379684097973524260381028672875591706176744964641085559474648931667035719613313888813848)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547649963748823133986640993682633554289917038088827503250560630701424648 := by
  have h := step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))))) 18840
  rw [show get s29 18840 = 61514547649963748823133986640993682633554289917038088827503250560630701424648 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547649963748823133986640993682633554289917038088827503250560630701424648)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547649963748823133986640993682633554289917038088827503250560630701424648 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547649963748823133986640993682633554289917038088827503250560630701424648 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b48,b49,b60,b61,b62,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j4.mpr trivial)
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
    exact eq.mpr (j8.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b48 b49 b60 b61 b62 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127
