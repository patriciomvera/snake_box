import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72022507954179) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 21441080778755) (leaf 21441483431939)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4342023) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 44535120011273) (leaf 57729259741193)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4260111))) (.fork (.fork (leaf 4292879) (leaf 44531361898509)) (.fork (leaf 79715733987337) (.fork (leaf 44532435656719) (leaf 79716807745551)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 29138736029701)))) (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4325653) (leaf 4342037))) (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990170652690)) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 65426780774423) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 18143619768341) (leaf 84114854322197))) (.fork (.fork (leaf 84114854322185) (leaf 35737953378329)) (.fork (leaf 85214097530891) (.fork (leaf 85218258296859) (leaf 85218258313243)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 27, 43, 75] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524))))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 713101823203226734181224775704)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4292897)) (.fork (leaf 4325665) (leaf 4342049))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528357404677) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 2, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4260135) (leaf 4358439))) (.fork (.fork (leaf 31338833174565) (leaf 22542605918217)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4374829)) (.fork (leaf 25841409253391) (.fork (leaf 34637770711055) (leaf 747768376060085867642511212558)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4358447))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (leaf 35737416605713) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4358451)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99513654485029) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 66528305684533) (.fork (leaf 4243765) (leaf 65424633258023))))) (.fork (.fork (.fork (leaf 100613300346931) (leaf 65425170161703)) (.fork (leaf 100609542250535) (leaf 65425170161687))) (.fork (.fork (leaf 66528439902263) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 66524279136309) (leaf 35737953558569)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 59, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (leaf 66524279136281))) (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 70926620696633) (leaf 34638576115739)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (leaf 68723570745373))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 34638576148527) (leaf 34638307647519)) (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254))) (.fork (.fork (leaf 4211007) (leaf 4358463)) (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4227397) (leaf 4243781)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 44535523123271) (.fork (leaf 48933703852041) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4309323) (leaf 4391243))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 4211023) (leaf 44535523123217))))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603)) (.fork (leaf 4325715) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 68727329235029) (leaf 4342101)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65426781003847) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 66528440164439)) (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 66526963769417) (leaf 66526426767385))) (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072694811) (.fork (leaf 68725718556701) (leaf 866625127531766708720460480542)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4366867)) (.fork (leaf 124801482793059) (leaf 124801751244899))) (.fork (.fork (leaf 124802288115811) (leaf 124802288148579)) (.fork (leaf 124801751212099) (.fork (leaf 124802288083011) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4243813)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 66527500738601) (leaf 66527500509225))) (.fork (.fork (leaf 67627415068771) (leaf 68726792478765)) (.fork (leaf 68726792429613) (.fork (leaf 61030076637231) (leaf 61029808201775))))) (.fork (.fork (.fork (leaf 906244044492249402425136169038) (leaf 4260207)) (.fork (leaf 4358511) (leaf 4334095))) (.fork (.fork (leaf 65428794531939) (leaf 67627952005219)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 68727597867123)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 68727329415221)) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 70926889590901))))) (.fork (.fork (.fork (leaf 66528440377431) (leaf 69827109511271)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 926053502972486242928262037558) (leaf 4358519)) (.fork (leaf 70926621139001) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 137997233135739) (leaf 68727732068443))) (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 70926889607277)) (.fork (leaf 70926889607229) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4358525) (.fork (leaf 4235779) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987)))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 108311090339971) (.fork (leaf 960700713901814876047806603268) (leaf 4473221)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 30] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 84122371432583)) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 970605443289473469417939566600) (.fork (leaf 88520954880137) (leaf 4456841)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113811198713999) (leaf 113811198828687)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985452865374135659451705769998) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4571535)) (.fork (leaf 114908697059465) (.fork (leaf 114909770817679) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 100615985504407))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 101717107744919) (.fork (leaf 84122774184073) (leaf 119307280507029)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84122774085657) (leaf 101715094462489)) (.fork (leaf 119307280490633) (leaf 119307280392217))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))))) (.fork (.fork (.fork (leaf 106115288539289) (leaf 123709622067353)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 87421577519247) (leaf 122608365592731))) (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 123705863954585)) (.fork (leaf 123705863954577) (.fork (leaf 123705863938201) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 124805778268291))) (.fork (.fork (leaf 99517413499013) (leaf 1044890913106860332580175134758)) (.fork (leaf 4506023) (.fork (leaf 102816082665643) (leaf 97318390292525)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915460059181) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686)))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 99517816021045) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4440501) (leaf 4473269)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135801968418983) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 106115691389111)) (.fork (leaf 4407735) (.fork (leaf 4522423) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 101717107974297) (leaf 106115288719513)) (.fork (leaf 106115288703129) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (leaf 103915996946589)) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 140200686117051)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 140200551866543)) (.fork (leaf 140200551833775) (.fork (leaf 140200551768223) (leaf 141304358510783))))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4571585)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 125908377247941) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 4456903)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4587979)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 123709890896077) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4489677) (leaf 4587981)) (.fork (leaf 113813078204559) (leaf 131406606491851))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 123710025113807) (leaf 123709085573325)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (.fork (leaf 132505178595473) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 121510330785989)) (.fork (leaf 121510330785941) (.fork (leaf 121510599237717) (leaf 119311307415637)))) (.fork (.fork (leaf 121510330671189) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)) (.fork (leaf 123710025179351) (leaf 123709622509781))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509721)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 121510733373595))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 138003407790235) (leaf 123709890978005))) (.fork (.fork (leaf 123709890977997) (leaf 123709890928845)) (.fork (leaf 123709890928797) (.fork (leaf 123709890863261) (leaf 140202833862875)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 140202699579599) (leaf 140202699579551)) (.fork (leaf 141304358772959) (.fork (leaf 123710025179297) (leaf 1188499817268446144018875940960))))) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129207986053219) (leaf 129208120270947))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4555241) (leaf 4588009)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 132507057873069) (leaf 130307900154029))) (.fork (.fork (leaf 132507057823917) (leaf 132507057627309)) (.fork (leaf 140203907735787) (.fork (leaf 140203907735783) (leaf 140203907735759))))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773452463) (.fork (leaf 141304358904047) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 134706483716275) (.fork (leaf 1238016210762704572061983604852) (leaf 4473333))))) (.fork (.fork (.fork (leaf 140204310421687) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 4497955) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889967)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (leaf 140204310388959))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (.fork (leaf 141304358904033) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141303419248833)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1990771) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))) (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 137998977949721) (.fork (leaf 100617461096501) (leaf 138003004481621)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (.fork (leaf 11677319179) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 9866182672)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 19 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 11275493416)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 12886106176) (leaf 13691412556)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 37 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11678277678) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (.fork (leaf 105564391079976) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 113260972589096)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩,⟨(jointC h 19 0 32 1 (by decide)),⟨(jointC h 19 0 37 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 131952670539816) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 112161863598126) (leaf 113261375242286))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (leaf 12080144436) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩,⟨(jointC h 19 0 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 131953610063926) (.fork (leaf 12885450816) (leaf 13087801408))))) (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576)))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 55 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (.fork (leaf 116562057658446) (leaf 117661569302606))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 131955623329876)) (.fork (leaf 131955757547606) (.fork (leaf 2236427) (leaf 2433035)))) (.fork (.fork (leaf 2433163) (leaf 2629643)) (.fork (leaf 2695179) (.fork (leaf 3088395) (leaf 3285003)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 3793035)) (.fork (leaf 3940363) (.fork (leaf 3940491) (leaf 4071435))))) (.fork (.fork (.fork (leaf 4071563) (leaf 19932512272)) (.fork (leaf 20737818640) (leaf 21543125008))) (.fork (.fork (leaf 25301221392) (leaf 27448705040)) (.fork (leaf 28925100048) (.fork (leaf 30133059600) (leaf 30938365968)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩,⟨(endpointC h 4 0 47 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩,⟨(endpointC h 7 0 22 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31475236880) (leaf 32280543248)) (.fork (leaf 33354285072) (leaf 34293809168))) (.fork (.fork (leaf 2433171) (leaf 2629779)) (.fork (leaf 3088531) (.fork (leaf 3350675) (leaf 3530899))))) (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579)))) (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 2236451) (.fork (leaf 2433059) (leaf 2433187)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 41 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 62 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 3088419))) (.fork (.fork (leaf 3285027) (leaf 3596451)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3776547))))) (.fork (.fork (.fork (leaf 3776675) (leaf 3940515)) (.fork (leaf 4071459) (leaf 4071587))) (.fork (.fork (leaf 18322096168) (leaf 19932708904)) (.fork (leaf 20335362088) (.fork (leaf 21543321640) (leaf 22080192552)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩,⟨(endpointC h 19 0 22 0 (by decide)),⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22482845736) (leaf 25301418024)) (.fork (leaf 25569853480) (leaf 26912030760))) (.fork (.fork (leaf 30133256232) (leaf 30938562600)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 34294005800))))) (.fork (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 25301467182) (leaf 26912079918)))) (.fork (.fork (leaf 29462216750) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33354530862)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 38 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩,⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 37 1 (by decide))⟩,⟨(endpointC h 19 0 47 1 (by decide)),⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 26 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 20335460404) (leaf 21543419956))) (.fork (.fork (leaf 22080290868) (leaf 25301516340)) (.fork (leaf 26912129076) (.fork (leaf 30133354548) (leaf 30938660916))))) (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 18322210870) (leaf 19932823606))) (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 25301532726) (.fork (leaf 26912145462) (leaf 30938677302)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 59 0 (by decide)),⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280854582) (leaf 18322292800)) (.fork (leaf 19127599168) (leaf 19932905536))) (.fork (.fork (leaf 20201340992) (leaf 20335558720)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22885695552))))) (.fork (.fork (.fork (leaf 23019913280) (leaf 23959437376)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 26912227392)))) (.fork (.fork (leaf 27851751488) (leaf 29328146496)) (.fork (leaf 30133452864) (.fork (leaf 30938759232) (leaf 31072976960)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 13 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 21 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 49 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 14 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 34294202432) (leaf 2236483))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2793539))))) (.fork (.fork (.fork (leaf 2809923) (leaf 3088451)) (.fork (leaf 3285059) (.fork (leaf 3350595) (leaf 3678275)))) (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 3793091) (leaf 3940419)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 62 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 0 11 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322391116))) (.fork (.fork (leaf 19933003852) (leaf 20738310220)) (.fork (leaf 21543616588) (.fork (leaf 22483140684) (leaf 25301712972))))) (.fork (.fork (.fork (leaf 26912325708) (leaf 27449196620)) (.fork (leaf 28925591628) (.fork (leaf 29328244812) (leaf 29462462540)))) (.fork (.fork (leaf 30133551180) (leaf 32281034828)) (.fork (leaf 33354776652) (.fork (leaf 18322407502) (leaf 19933020238)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩,⟨(endpointC h 37 0 31 0 (by decide)),⟨(endpointC h 37 0 38 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩,⟨(endpointC h 37 0 22 1 (by decide)),⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 47 1 (by decide))⟩,⟨(endpointC h 37 0 55 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335673422) (leaf 21543632974)) (.fork (leaf 25301729358) (leaf 26912342094))) (.fork (.fork (leaf 27449213006) (leaf 29328261198)) (.fork (leaf 29462478926) (.fork (leaf 30133567566) (leaf 30938873934))))) (.fork (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 19933069396) (leaf 20335722580))) (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 26912391252) (.fork (leaf 30133616724) (leaf 30938923092)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 26 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354842196) (leaf 19933085782)) (.fork (leaf 21543698518) (leaf 22080569430))) (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 30938939478) (.fork (leaf 32281116758) (leaf 33354858582))))) (.fork (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 22080782448)))) (.fork (.fork (leaf 23020306544) (leaf 25302007920)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 28925886576)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 42 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29462757488) (leaf 30133846128)) (.fork (leaf 30939152496) (leaf 31476023408))) (.fork (.fork (leaf 31610241136) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 34294595696) (leaf 46440415236))))) (.fork (.fork (.fork (leaf 7291573) (leaf 7586683)) (.fork (leaf 46708883464) (leaf 64700539577))) (.fork (.fork (leaf 46843117578) (leaf 67250987707)) (.fork (leaf 46977351692) (.fork (leaf 69801435837) (leaf 8815633)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 55 0 62 1 (by decide)),(missingC h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 1 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 2 1 (by decide) (by decide))⟩,⟨(missingC h 3 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 3 2 (by decide))⟩⟩,⟨⟨(missingC h 4 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 3 (by decide))⟩,⟨(missingC h 5 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 4 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 4 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9110581) (leaf 47380054034)) (.fork (leaf 77184312003) (leaf 9716863))) (.fork (.fork (leaf 10011811) (leaf 10306759)) (.fork (leaf 10601707) (.fork (leaf 10896655) (leaf 48185458718))))) (.fork (.fork (.fork (leaf 11191603) (leaf 91815830223)) (.fork (leaf 11486551) (.fork (leaf 11502937) (leaf 48453926946)))) (.fork (.fork (leaf 96648258259) (leaf 96782492371)) (.fork (leaf 12092833) (.fork (leaf 12109219) (leaf 48722395174)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 4 (by decide) (by decide)),(missingC h 8 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 5 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 5 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 5 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide) (by decide)),(missingC h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 5 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 5 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide) (by decide)),(missingC h 16 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 6 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 6 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 7 (by decide) (by decide)),(missingC h 18 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101614920407) (leaf 101749154519)) (.fork (leaf 12699115) (leaf 12715501))) (.fork (.fork (leaf 48990863402) (leaf 106581582555)) (.fork (leaf 106715816667) (.fork (leaf 13305397) (leaf 13321783))))) (.fork (.fork (.fork (leaf 13600345) (leaf 13616731)) (.fork (leaf 13895293) (leaf 13911679))) (.fork (.fork (leaf 14190241) (leaf 14206627)) (.fork (leaf 14485189) (.fork (leaf 14501575) (leaf 14780137)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 7 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide))⟩⟩,⟨⟨(missingC h 20 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 8 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 8 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 8 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14796523) (leaf 15075085)) (.fork (leaf 15091471) (leaf 50064736314))) (.fork (.fork (leaf 126045528811) (leaf 126179762923)) (.fork (leaf 50198970428) (.fork (leaf 128595976941) (leaf 128730211053))))) (.fork (.fork (.fork (leaf 15992701) (leaf 16009087)) (.fork (leaf 50467438656) (.fork (leaf 133562639089) (leaf 133696873201)))) (.fork (.fork (leaf 50601672770) (leaf 136113087219)) (.fork (leaf 136247321331) (.fork (leaf 16910317) (leaf 16926703)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 8 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide) (by decide)),(missingC h 28 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 9 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide))⟩,⟨(missingC h 29 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 10 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide) (by decide))⟩,⟨(missingC h 31 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 31 12 (by decide))⟩⟩⟩,⟨⟨(missingC h 32 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 12 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 13 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 13 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 50870140998) (leaf 17221651)) (.fork (leaf 141079749367) (leaf 17516599))) (.fork (.fork (leaf 17811547) (leaf 18106495)) (.fork (leaf 18401443) (.fork (leaf 18696391) (leaf 18991339))))) (.fork (.fork (.fork (leaf 19286287) (leaf 19581235)) (.fork (leaf 19876183) (.fork (leaf 52212482138) (leaf 165376123659)))) (.fork (.fork (leaf 20482465) (leaf 20777413)) (.fork (leaf 21072361) (.fork (leaf 21367309) (leaf 21662257)))))) :=
  ⟨⟨⟨⟨(missingC h 34 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide) (by decide)),⟨(missingC h 44 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21957205) (leaf 22252153)) (.fork (leaf 53286355050) (leaf 184840069915))) (.fork (.fork (leaf 53420589164) (leaf 187390518045)) (.fork (leaf 23169769) (.fork (leaf 23464717) (leaf 53823291506))))) (.fork (.fork (.fork (leaf 194773394211) (leaf 53957525620)) (.fork (leaf 197323842341) (.fork (leaf 24382333) (leaf 24677281)))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide))⟩,⟨(missingC h 52 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide))⟩⟩,⟨⟨(missingC h 53 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide)),(missingC h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide)),(missingC h 57 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022507954179) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 21441080778755) (leaf 21441483431939)))))) (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4342023) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 44535120011273) (leaf 57729259741193)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4260111))) (.fork (.fork (leaf 4292879) (leaf 44531361898509)) (.fork (leaf 79715733987337) (.fork (leaf 44532435656719) (leaf 79716807745551)))))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 29138736029701)))) (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4325653) (leaf 4342037))) (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990170652690)) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 65426780774423) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 18143619768341) (leaf 84114854322197))) (.fork (.fork (leaf 84114854322185) (leaf 35737953378329)) (.fork (leaf 85214097530891) (.fork (leaf 85218258296859) (leaf 85218258313243)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524))))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 713101823203226734181224775704))))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4292897)) (.fork (leaf 4325665) (leaf 4342049))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528357404677) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 727958917284696619459446849542)))))) (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 4260135) (leaf 4358439))) (.fork (.fork (leaf 31338833174565) (leaf 22542605918217)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4374829)) (.fork (leaf 25841409253391) (.fork (leaf 34637770711055) (leaf 747768376060085867642511212558)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4358447))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (leaf 35737416605713) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4358451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99513654485029) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 66528305684533) (.fork (leaf 4243765) (leaf 65424633258023))))) (.fork (.fork (.fork (leaf 100613300346931) (leaf 65425170161703)) (.fork (leaf 100609542250535) (leaf 65425170161687))) (.fork (.fork (leaf 66528439902263) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 66524279136309) (leaf 35737953558569)))))) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (leaf 66524279136281))) (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 70926620696633) (leaf 34638576115739)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (leaf 68723570745373))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 34638576148527) (leaf 34638307647519)) (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254))) (.fork (.fork (leaf 4211007) (leaf 4358463)) (.fork (leaf 35738356228129) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4227397) (leaf 4243781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 44535523123271) (.fork (leaf 48933703852041) (leaf 812149115899509319876720754696))))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 817101480593356629586108497930)) (.fork (leaf 4309323) (leaf 4391243))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 4211023) (leaf 44535523123217))))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 48934106603603)) (.fork (leaf 4325715) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 68727329235029) (leaf 4342101)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426781003847) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 66528440164439)) (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 66526963769417) (leaf 66526426767385))) (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072694811) (.fork (leaf 68725718556701) (leaf 866625127531766708720460480542)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4366867)) (.fork (leaf 124801482793059) (leaf 124801751244899))) (.fork (.fork (leaf 124802288115811) (leaf 124802288148579)) (.fork (leaf 124801751212099) (.fork (leaf 124802288083011) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4243813)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 66527500738601) (leaf 66527500509225))) (.fork (.fork (leaf 67627415068771) (leaf 68726792478765)) (.fork (leaf 68726792429613) (.fork (leaf 61030076637231) (leaf 61029808201775))))) (.fork (.fork (.fork (leaf 906244044492249402425136169038) (leaf 4260207)) (.fork (leaf 4358511) (leaf 4334095))) (.fork (.fork (leaf 65428794531939) (leaf 67627952005219)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 68727597867123)))))) (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 68727329415221)) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 70926889590901))))) (.fork (.fork (.fork (leaf 66528440377431) (leaf 69827109511271)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 926053502972486242928262037558) (leaf 4358519)) (.fork (leaf 70926621139001) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 137997233135739) (leaf 68727732068443))) (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595)))))) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 70926889607277)) (.fork (leaf 70926889607229) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4358525) (.fork (leaf 4235779) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987)))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 108311090339971) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 84122371432583)) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 970605443289473469417939566600) (.fork (leaf 88520954880137) (leaf 4456841)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113811198713999) (leaf 113811198828687)) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985452865374135659451705769998) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4571535)) (.fork (leaf 114908697059465) (.fork (leaf 114909770817679) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 100615985504407))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 101717107744919) (.fork (leaf 84122774184073) (leaf 119307280507029)))))) (.fork (.fork (.fork (.fork (leaf 84122774085657) (leaf 101715094462489)) (.fork (leaf 119307280490633) (leaf 119307280392217))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))))) (.fork (.fork (.fork (leaf 106115288539289) (leaf 123709622067353)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 87421577519247) (leaf 122608365592731))) (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 123705863954585)) (.fork (leaf 123705863954577) (.fork (leaf 123705863938201) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 124805778268291))) (.fork (.fork (leaf 99517413499013) (leaf 1044890913106860332580175134758)) (.fork (leaf 4506023) (.fork (leaf 102816082665643) (leaf 97318390292525)))))) (.fork (.fork (.fork (.fork (leaf 103915460059181) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686)))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 101717107974323))))) (.fork (.fork (.fork (leaf 99517816021045) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4440501) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 135801968418983) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 106115691389111)) (.fork (leaf 4407735) (.fork (leaf 4522423) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 101717107974297) (leaf 106115288719513)) (.fork (leaf 106115288703129) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (leaf 103915996946589)) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 140200686117051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 140200551866543)) (.fork (leaf 140200551833775) (.fork (leaf 140200551768223) (leaf 141304358510783))))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4571585)))))) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 125908377247941) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 4456903)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4587979))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 123709890896077) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4489677) (leaf 4587981)) (.fork (leaf 113813078204559) (leaf 131406606491851))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 123710025113807) (leaf 123709085573325)))))) (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (.fork (leaf 132505178595473) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 121510330785989)) (.fork (leaf 121510330785941) (.fork (leaf 121510599237717) (leaf 119311307415637)))) (.fork (.fork (leaf 121510330671189) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)) (.fork (leaf 123710025179351) (leaf 123709622509781))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509721)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 121510733373595))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 138003676356763)) (.fork (leaf 138003407790235) (leaf 123709890978005))) (.fork (.fork (leaf 123709890977997) (leaf 123709890928845)) (.fork (leaf 123709890928797) (.fork (leaf 123709890863261) (leaf 140202833862875)))))) (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 140202699579599) (leaf 140202699579551)) (.fork (leaf 141304358772959) (.fork (leaf 123710025179297) (leaf 1188499817268446144018875940960))))) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129207986053219) (leaf 129208120270947))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4555241) (leaf 4588009)))))) (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 132507057873069) (leaf 130307900154029))) (.fork (.fork (leaf 132507057823917) (leaf 132507057627309)) (.fork (leaf 140203907735787) (.fork (leaf 140203907735783) (leaf 140203907735759))))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773452463) (.fork (leaf 141304358904047) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 134706483716275) (.fork (leaf 1238016210762704572061983604852) (leaf 4473333))))) (.fork (.fork (.fork (leaf 140204310421687) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 4497955) (leaf 140204578857083)))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889967)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (leaf 140204310388959))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (.fork (leaf 141304358904033) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141303419248833)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1990771) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2089087) (leaf 2105473)))) (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 137998977949721) (.fork (leaf 100617461096501) (leaf 138003004481621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (.fork (leaf 11677319179) (leaf 12885426187)) (.fork (leaf 12886040640) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 9866182672)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 11275493416)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 12886106176) (leaf 13691412556)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11678277678) (leaf 12885426211))) (.fork (.fork (leaf 12886237248) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (.fork (leaf 105564391079976) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 113260972589096)))))) (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 131952670539816) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 112161863598126) (leaf 113261375242286))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (leaf 12080144436) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 131953610063926) (.fork (leaf 12885450816) (leaf 13087801408))))) (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576)))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))))) (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (.fork (leaf 116562057658446) (leaf 117661569302606))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 131955623329876)) (.fork (leaf 131955757547606) (.fork (leaf 2236427) (leaf 2433035)))) (.fork (.fork (leaf 2433163) (leaf 2629643)) (.fork (leaf 2695179) (.fork (leaf 3088395) (leaf 3285003)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 3793035)) (.fork (leaf 3940363) (.fork (leaf 3940491) (leaf 4071435))))) (.fork (.fork (.fork (leaf 4071563) (leaf 19932512272)) (.fork (leaf 20737818640) (leaf 21543125008))) (.fork (.fork (leaf 25301221392) (leaf 27448705040)) (.fork (leaf 28925100048) (.fork (leaf 30133059600) (leaf 30938365968)))))) (.fork (.fork (.fork (.fork (leaf 31475236880) (leaf 32280543248)) (.fork (leaf 33354285072) (leaf 34293809168))) (.fork (.fork (leaf 2433171) (leaf 2629779)) (.fork (leaf 3088531) (.fork (leaf 3350675) (leaf 3530899))))) (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579)))) (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 2236451) (.fork (leaf 2433059) (leaf 2433187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 3088419))) (.fork (.fork (leaf 3285027) (leaf 3596451)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3776547))))) (.fork (.fork (.fork (leaf 3776675) (leaf 3940515)) (.fork (leaf 4071459) (leaf 4071587))) (.fork (.fork (leaf 18322096168) (leaf 19932708904)) (.fork (leaf 20335362088) (.fork (leaf 21543321640) (leaf 22080192552)))))) (.fork (.fork (.fork (.fork (leaf 22482845736) (leaf 25301418024)) (.fork (leaf 25569853480) (leaf 26912030760))) (.fork (.fork (leaf 30133256232) (leaf 30938562600)) (.fork (leaf 32280739880) (.fork (leaf 33354481704) (leaf 34294005800))))) (.fork (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 25301467182) (leaf 26912079918)))) (.fork (.fork (leaf 29462216750) (leaf 30133305390)) (.fork (leaf 30938611758) (.fork (leaf 32280789038) (leaf 33354530862)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 20335460404) (leaf 21543419956))) (.fork (.fork (leaf 22080290868) (leaf 25301516340)) (.fork (leaf 26912129076) (.fork (leaf 30133354548) (leaf 30938660916))))) (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 18322210870) (leaf 19932823606))) (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 25301532726) (.fork (leaf 26912145462) (leaf 30938677302)))))) (.fork (.fork (.fork (.fork (leaf 32280854582) (leaf 18322292800)) (.fork (leaf 19127599168) (leaf 19932905536))) (.fork (.fork (leaf 20201340992) (leaf 20335558720)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22885695552))))) (.fork (.fork (.fork (leaf 23019913280) (leaf 23959437376)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 26912227392)))) (.fork (.fork (leaf 27851751488) (leaf 29328146496)) (.fork (leaf 30133452864) (.fork (leaf 30938759232) (leaf 31072976960))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 34294202432) (leaf 2236483))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2793539))))) (.fork (.fork (.fork (leaf 2809923) (leaf 3088451)) (.fork (leaf 3285059) (.fork (leaf 3350595) (leaf 3678275)))) (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 3793091) (leaf 3940419)))))) (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322391116))) (.fork (.fork (leaf 19933003852) (leaf 20738310220)) (.fork (leaf 21543616588) (.fork (leaf 22483140684) (leaf 25301712972))))) (.fork (.fork (.fork (leaf 26912325708) (leaf 27449196620)) (.fork (leaf 28925591628) (.fork (leaf 29328244812) (leaf 29462462540)))) (.fork (.fork (leaf 30133551180) (leaf 32281034828)) (.fork (leaf 33354776652) (.fork (leaf 18322407502) (leaf 19933020238))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20335673422) (leaf 21543632974)) (.fork (leaf 25301729358) (leaf 26912342094))) (.fork (.fork (leaf 27449213006) (leaf 29328261198)) (.fork (leaf 29462478926) (.fork (leaf 30133567566) (leaf 30938873934))))) (.fork (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 19933069396) (leaf 20335722580))) (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 26912391252) (.fork (leaf 30133616724) (leaf 30938923092)))))) (.fork (.fork (.fork (.fork (leaf 33354842196) (leaf 19933085782)) (.fork (leaf 21543698518) (leaf 22080569430))) (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 30938939478) (.fork (leaf 32281116758) (leaf 33354858582))))) (.fork (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 22080782448)))) (.fork (.fork (leaf 23020306544) (leaf 25302007920)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 28925886576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29462757488) (leaf 30133846128)) (.fork (leaf 30939152496) (leaf 31476023408))) (.fork (.fork (leaf 31610241136) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 34294595696) (leaf 46440415236))))) (.fork (.fork (.fork (leaf 7291573) (leaf 7586683)) (.fork (leaf 46708883464) (leaf 64700539577))) (.fork (.fork (leaf 46843117578) (leaf 67250987707)) (.fork (leaf 46977351692) (.fork (leaf 69801435837) (leaf 8815633)))))) (.fork (.fork (.fork (.fork (leaf 9110581) (leaf 47380054034)) (.fork (leaf 77184312003) (leaf 9716863))) (.fork (.fork (leaf 10011811) (leaf 10306759)) (.fork (leaf 10601707) (.fork (leaf 10896655) (leaf 48185458718))))) (.fork (.fork (.fork (leaf 11191603) (leaf 91815830223)) (.fork (leaf 11486551) (.fork (leaf 11502937) (leaf 48453926946)))) (.fork (.fork (leaf 96648258259) (leaf 96782492371)) (.fork (leaf 12092833) (.fork (leaf 12109219) (leaf 48722395174)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101614920407) (leaf 101749154519)) (.fork (leaf 12699115) (leaf 12715501))) (.fork (.fork (leaf 48990863402) (leaf 106581582555)) (.fork (leaf 106715816667) (.fork (leaf 13305397) (leaf 13321783))))) (.fork (.fork (.fork (leaf 13600345) (leaf 13616731)) (.fork (leaf 13895293) (leaf 13911679))) (.fork (.fork (leaf 14190241) (leaf 14206627)) (.fork (leaf 14485189) (.fork (leaf 14501575) (leaf 14780137)))))) (.fork (.fork (.fork (.fork (leaf 14796523) (leaf 15075085)) (.fork (leaf 15091471) (leaf 50064736314))) (.fork (.fork (leaf 126045528811) (leaf 126179762923)) (.fork (leaf 50198970428) (.fork (leaf 128595976941) (leaf 128730211053))))) (.fork (.fork (.fork (leaf 15992701) (leaf 16009087)) (.fork (leaf 50467438656) (.fork (leaf 133562639089) (leaf 133696873201)))) (.fork (.fork (leaf 50601672770) (leaf 136113087219)) (.fork (leaf 136247321331) (.fork (leaf 16910317) (leaf 16926703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 50870140998) (leaf 17221651)) (.fork (leaf 141079749367) (leaf 17516599))) (.fork (.fork (leaf 17811547) (leaf 18106495)) (.fork (leaf 18401443) (.fork (leaf 18696391) (leaf 18991339))))) (.fork (.fork (.fork (leaf 19286287) (leaf 19581235)) (.fork (leaf 19876183) (.fork (leaf 52212482138) (leaf 165376123659)))) (.fork (.fork (leaf 20482465) (leaf 20777413)) (.fork (leaf 21072361) (.fork (leaf 21367309) (leaf 21662257)))))) (.fork (.fork (.fork (.fork (leaf 21957205) (leaf 22252153)) (.fork (leaf 53286355050) (leaf 184840069915))) (.fork (.fork (leaf 53420589164) (leaf 187390518045)) (.fork (leaf 23169769) (.fork (leaf 23464717) (leaf 53823291506))))) (.fork (.fork (.fork (leaf 194773394211) (leaf 53957525620)) (.fork (leaf 197323842341) (.fork (leaf 24382333) (leaf 24677281)))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [329669314667782341886561420658827857926,249914984625692740376979467474434691083,779294511133,2795589178279578608743152335584827031729545696354209435681,43567507215594198805125342282715171,252573765135816230549585931142220648484,227315350220309965244915488546307739686,42512821916204311943080085215842343,38944762048520955777485351886524458,180786690887057399296261342489443831852,180786690887057399296261375476134842414,4536095224758256227553485590575,32886730854116157514563312765433374896712696565811,4496476306026850073976747790388,2177945403340812686520137377560824216293432,43567269502090665129625028923592764,196739373710084838569004015051107209278,4753999269073820604872522731583,3169205089899514502266808700992,140940972097,145237708866,24989711405599679413259709092335686,129130860616,42269670743487100654289191162679370,139865002059,3347527697054309484932488564813,146311647310,30506011840789780518678424959225937,3723878398533872701730916634709,26854801702185222375792807223038039,329668097554835392535778668967513034940,2206991148294064896001969964121238533673771585601999573182,39674790119581311752153971198857561,212692057483959033993285395959386706354,25962752021863400093065534578921911,25962752094399687139706233443357112,1644360053834124851057981014944967000494522,196739374185455023761037313553412002236,24016036828635119678110564402598334,2341281604157990682274428079804731822117314,3169205088866370713557492830659,2177964678688214697677821434983189379027396,265862476172014914599720371987679809990,43162096766047774152942870219264455,43242750948432238402841872903016905,144701559242,271180037251692689122488069898568995275,30830530399284353119650688324735436,252567355894381476621443718037472711118,3149471794041146863022618120655,141818535661185796564909271637272854428835873640262434512507344,370924697996726101379873524563576832359268147613060477977551795302307007467985,349213681264689820017181316405279281864867722045068146219105765107032162472402,265862395022569459364472591800288678356,2700651025758472944734267859712008238141910,32454242362093741088905258800255449,2911758290802637286683556647386,25962752089563983969351706162401757,271180767438245461506337321580575330783,289791500535351403257753963260164870625,37321971159045143031472553543995875,36348465030176330186136438178845157,297767761025218770251015761027040023016,36348603640774365979220955191316970,25962752089563983807211123655053804,41657524977320113908159717963498964063937754141168,3961659608259324773984574607859,329669314529129430118844100839923421685,212692057454248473050364196373801210359,41945152189828673927506035142103544,24016036850396227171037260188619258,2733473160643470340087429075451,204715715923870748239973569215937516029,252573765581478272060221599537257943551]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 33792016372016429068702898335871201928178073873516588165335131201601880108106371622221480555384893004155530112345101064345806168914699748631504336938041292155255924317901845394375992601080271515589314418667461560329344374442289385227329538529215339539788037612516231182613100788421254515660606788677321251978290022993759846383420822848754699458755344610054608966077706093799650190943937258503228501245181074637533757698664777577413519572311734365618283924035453870022061292536163465103446421320972385312990640231012778203951711881707420844190216287641785136680728356340290095108292063384366814935776600396275791556375841250656435253422536565618655924847531731027196601932546472920626295251735816603382168026198378810343671008546120388289645166346492715076883751447657437925447169957293246974945636548224283394410358746303815893194000182848238049756166237044864231061119865675484013206418008112862898396062217116602553920677375141452262952303160743587774382262508364812933406718306547933285880578592219756114644485417390053515307501079424283506019463345618041472658123626534421530177617712115318375173255301739112433621133953626447766643129057168682692727604167387128790299263055757767915662033683311194500337370432505714775869509703776465904854524382741412001160227370243368830257687899766102982835289824329835670793780417061546894647269448594366356135066203723409263685317008730332822207602219538214938422898179133892143944766278046348262037853787675254256241736898851675057197917576183037812144687695012477082563180414311186489521412203795301090482411605595551113974256166634663811919128056674162479086530785310012910673028253228706924292825724287372944388749003700269617980168736978353369311802775649746269523133060080233753060579971956745789619757439105418469449283431267221337445366367681398500883703974976905878701818111174614280996065228577145680664154725524006210889334280465599628323409073215062404218604197259214142666312375333561666016297866731531039683363832650226299021203149231270748036042982761718312842776855057463557764984553692058296433276290316229342195702576140592889784186945681422920760701407928281651794773369472203058845872944166353477563548632463910556176503144391230069755203450053892076900273516923149377924779465220454719128713268722825989383100447170307486523307445019039220998492462115465665089918153927516342922777407996375612925510337986218170180319222823274463059402266322808849072618108740569443365223685448641512961002539444767912353768036063598820515993881195037260539145931041481767564402708269108821321953179398489686852717849308783689948446791089582182626673261134495215650889914278689134223365512166847522227311215158332338493292476097232309546668442881181265421435223287018385811672105913529742917030172483098139777775702872284860448641826825333330622658131454328620935025738590597007122322821595008383817646154029245541268627351350698709008926256166752073848763501543632550255532057542055307050170568264115281667596594272615472805790928932212869110362740464201311441963900227504993777493712062645609550591354234035186144502943050792615943616030927073030771187774449755025815532752858550063819450023311183375551023037132156117436752587641440231761898761671586406172680462898518953982)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30830976061325863755319076650914304,3268289863133308068728265839105,40242826342711010456606833787802115,496667669902834662626884992627280289521766218142719801988102532242109038498310,30830530399284353119650679734309386,38944762048520955687408959950426636,305741587804222453912633502745214980622,291121621541477460303176515840265359892,35537218114064400044272287634625046,24502874109260193320881697697501720,24502874146735860711267074377716249,1644360053834124834132871930343378427253274,200734117808355358642840545602935656988,30506011845625926320801133582651934,904041075565377960457624274094220849208906528489476640,196739374353872897248060642359234531874,329669314667782341886543331485206188580,1481004570367263352856031381048371540398630,24503042583951422942627205405413932,180786690877146625427060612515202601518,25962752089563983933327306921513520,30506011845625926320801136804270645,493049167114208026240671047814927360173263834565103260362917215935652886385207,298534343234,347394380356,366725272133,455856722506,464984642123,484314354252,484851290701,564317885012,583647597141,612642165334,631971877463,651301589592,700161626714,719492518491,42837340469862738669863241236419172,43486615319706200879726026239840870,495763044205707624570910992776068483013574849830704211082592003060838350361195,45434994447018386152554990564086382,6383830012924527,52284005576271794800,50950777357238407793,142263740544918568964722,37870727538269164147,49617549139278893684,138791064181,138790277750,138791588471,138792112760,41944676733798531495709248820712057,41944914447302065171209562179834490,139867361915,139863954045,139865526910,42269195287456958222492404841288320,145240330881,145236660866,145237971587,145238626948,489430664325502400412911806064237295280936844101117266735636433241614467895941,489430664325541895133684454533405863052849147544301992736684166435405601084038,146312368775,146312434312,493049167114168531519898399345758792401351531121918534361869482741861753197193,1257425263785782639191200395,45041333361668067980,140937761421,140938351246,140939399823,42593713841115384949275560861864592,142011306641,142012093074,142013141651,42918232394773811676058716882440852,143086883477,143085048470,143085179544,143085572761,143086752410,143087276699,43242988661935772078342186262139548,144159576733,144160363167,147384472224,147385389729,147387486882,147387093668,148457951910,148461097639,500286172691500793733871585908801786642180905163521069614335581742356323799720,149531693737,149534315178,150607008427,150605435564,150605370029,507523178268833055947844772471844780883010279205123604866801680742850894402222,507523178268872550668617420941013348654922582648308330867849413936642027590319,1951791976491613227922626557106102828411356889592374679951458767536,27277047345265709745,27313001375493984946,42269848960903835281478738002481845,43243424431337890851080237217977014,127618544730145851462618919374583894711,43567685481380364176538565123379896,127614650230198544068040666104337928889,42270799756893072633023721590887098,151547569558994949788781544544769544891,44542112777886345611356556604084924,147559886304563577687085467508182815421,24646544938501083838,25943819126769259199,25979773156997534400,29258793910103511745,29294747940331786946,33835088852551537347,33871042882779812548,35168237905673851589,35204271100739326662,2451989777603091145361986247,2454407924390225583064224456,37159692081219635016118158491751113,37322020676646271670718814619046602,32291636424574613711617968346075851,3169281252668908119266956415692,3169281252668872081673844429517,2852329912262680086762054226638,2852329916837526664636671988431,2733434475017242671953838478032,4437086614293784211702045217489,4437010451524426632295009489618,4437086614293820249297304687315,3723878398533908730527935632084,3723878398533872701730916668117,3723878398533908756916214698710,4952064843050818288247934423767,3723869935610413541557664486104,3763492480381300689683561190105,3723878398533908756920510714586,3466384448821147227393929188059,3624840776211147409582807519964,2674044787859293618926168249053,4753961791930654664802058638046,4753999269073784576075503768287,3307908778618033211142551573217,3723878398533908756920509666019,3248480404358026903089242706660,2753243933792595895187973280486,3882421773157893877671758271207,5051104882929962842485103203048,4575714142308998702820923478761,215350837716757361802056450171237143274,4753999269073820613670764810987,4753999269073820613670763238124,4575714142308998702820921643757,4575714142308998702819847901934,4753999269073820613668615754479,4833217761362263787724288037616,2753282622960706514065220506353,4437086614293820240499064181490,4437086614293820249297305211635,4437086614293820249295157203700,3169281252668908119269104423669,3307908780684086572791647113974,3149471793893482829642153792247,3248480404358026903089244672760,3248480403177309174984658391801,3248480404357900795702069695226,3723878398533854687332139700988,329669314667782337311174340452933964541,36348603640773628055414814773613310,25962722379003041012127721604518656,4753981135186526394226968138497,126831268482783738704264858611392076151940865446852719235559242550377957213821253153362690,126831086201922477013973544895968497753804767660802242344188838297351000079992839679185667,4549711394572603867728902718383357571207631623,26611551472501989533895802172478216,26611551472501989515868194491077385,35374939035030261663501614721929995,354244615838900883189965544579389297421,5620457541502900817219817707998975871757128463,30506011845625926320801142173078289,353584789282056866021444330250694628115,196739374185475575647508677245140505365,34238985495089327314007140776121110,36347989618887365047954577283879704,30506011840787713996911619969028894,305740289611161948329642283204863234848,249905249019560549562810733912290759457,495763044556198447164373607052621967096804263373741904234279711643620991210275,30830530399283615249872336041448229,305740289611161949215212099532488086311,3479275619725248328983523385117586881175982889,3308021213146746178520289317674,212690516020761455292052988652118086444,26611719851690145441419647567270701,30506011840787713996916018015605550,1341079759840499971006083916684386130050996685400183599,25962752094399687247816819930993458,25962752094407951443202838046872371,2700651025758472939899007879572004011414324,3961659608259324773984574411573,4068701551844115950609377074005474962509687129473401517216798288920350209477088054,36348613544293942338457013966607160,1677031144686099795064038543006562897466173,25962752094399687139712835882324798,41378651200962255605644569186603840,34888101768912445249923409650324290,265862475865002155865607695309296112451,196739374185453814540087808143394018117,204715715923870747649659740058528387910,196739374185453814540087812542514369351,37159860451945310204367207345001290,499381546994378696008366178832749063900989648218663337456248680691557949936460,25962752021863400093087530986476368,4728248039213607473803321072649480717419746130,27748455804794756830026510030836565,751327671079381300143742187551609514912241527158018902,180786690887019922300633359198328099672,36348613619248819020208301852234585,36348613619248819020188510105637722,269408099156990343750078204944663368059641247310123867,5268825141150053860269454463836,41378651200962255605622576806564701,7405904491031576252064866961809039751220057046279606506334,341258444614200906683808091031364788934652587824747360,24016036887872780005138174390309730,168821191800840131848027118312841203506587338117989,382684832059891027477579952728521698000615880430664597762809206178110684697448,38944762048520955777469957113123689,38944762048520955777467757552997226,196739374353872897543190533140078793579,30506011845625926573037906215736173,3724022261739514582722989003630,2901980534962489597410538748409165874565999,25962752021863252519134941309997937,36348613544294532688325962169226099,329669314529129426429441249515931177845,886073374391403111043590286479992213703827217709568887,24016036887872780095223363494253432,24016036850396079687169859078361979,37971087502988172222432345992631164,180786690877146625427060645501893612413,180786690877146625427060665297129739134,40242836246231619401088478442165121,24016036887874255834744861137048450,265862475864986437616253205729169937284,200727545010072261828227523482348884870,3248480403915305045320213468040,14274088619341189057533560571699034524809991053,329669314529122175530854708355058373519,329669314667782341886561350289278374800,30506011845625926320798943149822866,38944762012251852897356984680977299,23366871025125746707152700604683157,341258444614200919313745958197302217302307576102359959,13070008007877329390585916222886971994437736606207309878169,3248480404358008888690196353947,291120890849837898483242083660603265950,4437086614293658086717048525729,265862476172014912385984982352971142051,181454388682749623236625799429826548647,1611692281590009235987237189431478521697192,397739251164516792961962923,2814859607507293618933214021940750292456364,26611551472501694385977413647635374,13630809339457348391521168549581745,11683460271360928952060639893885876,196739374185475574466917056527728808886,138253991962742876746046859520825103290,496667669902834662626884992627280289559880502099504671800779704367532664591292,126831632733201031691114195015422525002092677651805639183149879923244708072899545537090493,489430664325502400412911806064237295319051128057902136548313605367038093988799,19148843016445345784024781799429058,41378651200962255605622572242146243,265862476172049973448723401007897777092,291120891097433160043116039172976743365,354245183993966258135752028319805182919,289791500535351403848500148974770361289,34888101785837554388561591849423818,289791500574969112473386983034631885772,289791500535351403996074101564446774222,6699966395648940775335718080620203115709363092101666948516650167997393,36348603640774365979214356245156819,285803329829580036330057194135986017237,507523178268844578698081004698748446745722700855275572527134926898133166625751,25962752096817538851017280993006553,200727545634048443732645679314963469275,36348613544293647100473241506714589,196739374185451395950524763940745122782,26611551471292030570492455897830368,196739374353835420547598536856754721762,329669314667782341886561420658827858915,7405904491031576252048251611940966137172410672213540475878,196739780467530425495439910442933425128,2700651024622628291533423876722973665039337,196739374185465904240951760211743478762,350223293471761720132748217600978828229702639801177071,3704068939758213198527815980018,196739780467606594905823523565910365171,25962752021862366931282223063634933,1377018814961397298710094143134070100016189727008232438,3723878398533908730527935534072,27098388727737259745465289083917306,92410168387665774227122023504932788791712350715015085452301307,4437085412451604391172205089788,329669314667782341886993695853505942526,196739373878445893723133114597585916927]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 351772167925034729494566159959208285464974471153260033315699304544224466299680336977990929609562748052202209709811342051826327891352209490301216637613448846022576946810945439965859974395557234207296649565862299576927436106096415993607555907634505468073226181760789507046968666664136821097473538533654462424516372308495612171010689418201397587226632756951113581908276060590680069499778308265176948043106668032316165210837069833585919042189378292777506183561284420231547957255481023013438946128485320189005317671629511443367174112431464448495455010846273851212739500726340335878342970730834438247954648031650358249654007437400893344152803341595874664121507424426860084128456670871158443656521781315588510003636874705826142575807290997329083362698218535077580901694616542017805322088078821465240770895333687950486359871789587069709605262192761990092035954404958214343607382853466706497761187683151806237617455194728260801628830968258090137559046140673948910263064896281664260682183549312363991675704028481050980617619367414105903914768781956070230235609208045937940420830390131192229539187191881145683180362848812791653463513432792815185431905475748154582314839519632520063183441326883854507850080389406130611128704628303300989796470812160316162481005781450485574532153588475266248815239126778908322234190238453853505585609672201471524014763158866800820016238283332735232021724580983128084314259162673872271469405641486403743264222234700853730367990309894860398632978396011877500727625334810055283546878531129962030448765819660902568592872736241744176859847978889406278143064300951654741421735467951834458071999122585803325846919653322400532052981213139869411198609234495141716739161134942635340750406323423827253648468518528515744141639527570986554405972454368957051363671422979966036080152709916065158424141153233072985187796478786955778703398689005201053956837235902805857798227764887133575608112060978656209216641850680512961644146308004198852479275031787947177141271840050684085202148768730340617348506171613908564687823475966822427203251582392303744085696458869886641629515016583295955119380107973604083582295220090390274685207813486471501225477802330407084661421232825988480028020428799436717833002640640905715256898338594654881556660668671151130835109280392210367321960720359117301337660029899957749519938079860758577241522746237950043708988806930306580954819263673108335523600533154821150751186568794350578073048153910222579504553154696566886474992812378160961102902333519779181387381965129394915264940436418901518485599303044983638912412656135919514335040610140044190182752564383067475833268224256618447306275313832653967387495283118885858395709188971887532811409908812870084625024298548117763575578101957559654797818363834703562022657026814186680395342404298133041678252730201965693104263243916659803779880181139217735580797963093161382054930809926861751807752137326266804824994021650974522739574001097456235384028553395290680718856917203039280676352068785212362946138748088638715868154451420915608162621283864762722981448467649203954746439748530784561963343338051311593533959602432366087155320349490588423353582186304570760576874087776234880386844781583881508399617828690062010750816939312102115151774413240963585833752062846401459041936398338473587114902660958583748701379038427421463873704558372543611670855748040839533077457944585140370982574598994453301693080489775336956343551670761786947292828058100267695125826466420141127090351434120377889874973690956061032225893053231589376555320224683470163708151198276737755918141281117712771573285055987414077840070557265306113500657370246254087497711150366194178198998589934193477971174717069286494559926775147035842637898727088771712992553186821267092287375043768932847437661933774725511665053835231447323538844706540045891940168665068460465894343646905852755361893163159271974994566792810937704980484124954328548677445656742890474311355190886978690428030839241718349006969991238411731636181481920608181757368012520865381464342989209416797720645504447007808200779902493925385053209162741322294334901292030372716096438832608563187034007541507435354861517079900362119027461474820596089602765272624401067070772753631801011338018080539264464494162656464447081486760324238456769480056672715438030624135344419208238312575438502754650387132672658909832570997195216706451089783375230378973395969930167700)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [252563705030939839788697532302248219650,25962752089563983933305310782460931,30505942512518736502702754286441479,329669314667782341887047811617607128072,305741506674584039602324779197553579018,2700651025758472939898860269590617316037647,329669314667782337606862684192157209616,354245183993957794326849152608494523410,180789044280397931634582743388680098836,41378651200962255605622568215614486,196739373700171646552944082047056745495,37321971167507476194809173950993433,348267877318712142683245419468543038491,4061290858133156872007050732513409558713614588184189024708798612829704617628963869,11280538133259982205459231384879482356524236259778277807134,30505942510100884899502292956058657,212686864563100137711684613937781183522,354245183993957793293813470082250150948,507523178268872551673002753429620499673889497167645666434630913528686496355366,359053624936848659371365417,455767690506018993347859501,2703702151933648721566110946350,35374384433056663080494796507845679,271180037271510610378578591138880164914,163706025371166080703984609698564168187927975171125,3723874771756449886640411513911,40242836246231324307233082828952634,22068687851210498055109441380160571,181246185890695916327689641719604732126376664405057,38944762012252443247195142530569283,355546061144855549454407854647941901825593424331470364565013601732464911750212,36348465030176330186136438178616389,24016036908427175359814274518651975,19983809010063978008470333803460376989959361640,36348613544294975410161736666748014,4437086614293820249295156974704,93180765825994329984526410408340021846707201807492,26286993318060046896767398479762565,29695695911199014045085832713802888,15482310327383114869869817492183654510962496052344023723655864049969604501952250942601,180786690877146625427060645504041391242,204715715923878001794837172006498735243,41378651200961074599653096927499404,38944762012252443193167331306804365,2901971893439053865579837921443282954589326,196739374353869270913323647443304453263,200732819238886146457214738907034752144,24989701541982181408923888724874386,291121621264178891503251301274023040147,957917871879315610108922875606253559101967573994181780,180786690877146625574670626888589120662,329669314667782341886867665433489052823,3169277634155644630609611986072,763336833646436657552187756830458282155015832314746013,3169272790188170816862733472927,27748455833809861944499745350948001,38944762012252738377101307678594210,1611688953327415915705866931619878406755491,329669314529127012267511116365095769253,2896650335486922270927977336381814061733030,119857585710319015125355296985217002404918193132711,38944762048523317050800976669185193,271180767418438420582623331999615292632,763336833646436657551538442419735596683711170840270074,5051103672675887553964964517117,7405832655303098032839588059269133716424428897701885908231,329669233399483760924209034749625668873,230704401814541546979103843542045233482922046134410741445103137346998854489377,4753998062509238274873430644035,2525822059446141796254522311335577134486967935522488554822,33270094709826820960665570415954417942460963239554957486351065552674260609881047733575,28162508938491734217878561489518534598756791834154730784617606132043126090,3248500955949368384789242484044,30506011840787713996911622384948557,196739374353835420990374437826412975439,30830530399281401352353118770599249,135594886706243647256598935185826911573,265862475835275876673440246468148991322,763336833646436657551538482038653885908436739641742742,126832664776050025063341410625659903593933044970051591986834484486971153516460127467705831,271180036974392908297564157524103140840,763336833646436657551538442419735596845847359327213041,33103021987555305858152680596968947,82372764762457952537349987730540792806546777354072323492355864375793032617739563298649736885906651581818755356159]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 22050567186533106290536353078564706425636971305302053593594396673467461016369399518018729193003516545248531357852827125896191364891929322182146762203053394205357691236832393317526449849441058411047022118692877984845561362686803209048320352223294074561122451429192845025951416510135623256263523097264807648046262987873311075079308097605634023465018577662385848282098404837564415378099487823749305938848354614650944021705623166639427468937192747136011775193288920278637179381553714744488860374133952381757630728333406478289026396042079927001187932793913100805548969548744263703478906645420215913706382529689624102358552863021450683512892481993999798937821773731478410682861704881171075066338091747013809634404018049347371406196329602584006510742309615193629829286719617131070049669764229761744544571579584713612704076577530386910542612214619186565631656123718879473168168829381748791764191056811419308694330803910481310681736129865558383290185638838254994406741327539025568591902573072792069953218752357330911696671767186924800717750960039333993678970362375920099110606213875766191746073908012696399419558788912128679960885206799398856942785934046961248753581587319702089976337515332236617658185188502361735357002936506010435331319184564145698837917923734888711641833842128017408598298715183856344222062855093397969763554579374489579615072204251762453905327674298434689405112287810010397763117672142101951267171322515074305797482725302974369380617085208808877903988857364502249518151161067495231847338207035363857048333835378850821138255134171688784661643313266772307119620203142329670776707410761070801975944555963243539476544555863383035095370278317530003936932212511957920833640185162305446181382213904503522918220767157148826849687110025411483173473953420581033488934649509111301102132693265347888418917144203417841501187634870003982744354202458447174012161011590095870155155831370794496645786085998657934160312189902799227911791535619155770815409826272152711827266483329983602875181902452391649270961441341441464066087466176232171595499323517662972923329848734506582073723087076054154367361503977483392363591011166165102255461504104734166216494244122098161263508401241766634605620720772158711787114729270402647337141141757628754733701486910773799743254556535606485425624371444573777299918188427468441867081100583817894718540590989923666259441031376115556738019423796899498687833041257741193392905931819040902181561338534411539383837407606828174222403940063098806216856941407987535886525097162737960884102100849263364679634474843397226985624512606816959866224926846911364094591834364307049239223639178581151507729048683780300478226763947639266690699767207522845935217516766479120341964247049995229574878914543423269430772526291946867838016228779230560619076634978200209049442035234612111309550094325279753452966211916129277670481368535181028163707086394579845110709865208082808135662542926910728556936895509298707380509853583287870901719905537240172455734413574233381279566560478370321879667049579611277034563528680496509026151552120135985674048122116659349183657327196313764679335026957484302320784111764975344084374593087103593413928160338)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [15482503024420169075103398752708833779417934890496938546894236507034106585840646985309,26611551471292030678585444024489566,38944752128075679929761952311547488,4753998060147964961446329063010,5620277838513471104152997434859958932336875112,35537218121317955232211248051066474,3383679019506195164679838232448158383390542095068301686511282872751725,4753999269073820598275452966513,297767842768886324823232579614715319931,30505942510100884917547477791118972,36348465030176330186129841108850301,11419206704401200025327748303118594524987528831,271180037271470711399096540311254210177,493049167114208027647183210226743747625461009008681725711255861188674566133379,1030352308396678145750697526672746093356980280113879841325612998471363304050163263352232888307979787540113,4536115777825355249546074101394,817866991656301982649348194107358537564837993154134579409583511187,27422946905149826026989546490664596,37159692092101738334143883918808725,1426203646406363384273394833048,21905774902143333542426947486848665,23853123972658047252902510973785754,203386325559850936588295129537867519643,36835133924360283479665662222243484,40242687689799242252896064964662942,3169277634155644652601455580831,5159836853209985630387390551712,3723874771756197649870732564129,5278660957928441062175480714914,5159874335076400882013458011811,5437269626206829298261298419364,22068687852418981315028874801878693,15482377042627079063856713258718569946544516314915021946088593141149127773646373688998,32453905642403350847580440816522920,24502874146737336648951355551454889,196739374353835420990320394630884529835,13247584645229733836846057142770467518093039276,40242826342711010330503845198173869,15578039514540277747539672810264238,18012681433662546104380550232938159,15577801776853504394489991856002736,22124778550444591377269651226605962137548789425,204715715923878000761675388690687989426,180786690877146625427060645501893744307,41657524977319446616675792362226858838780171884212,1377018814961397311337922372282001047773227418799969973,1377018815095212671564847581162046185396555404418619062,116933333969643018812124374463653944861820362954423,110356576607101801813367781867384436560106065499833,163706025371154781616953599482190788302644208735930,41657524977319448158416254658033963592196535981755,904041075565377960457137080297745826716770613829310140,32886730854124797821054468377034102546341315057341,2285681196533510132657742840354781131353221267914640594650361359042672476240852125555251222206,904032306555553959086863776766251526758219632680900287,593311274688,48552154674371923908289,43829788191502278694594,55635704398676391728835,36537494921189267140,36573528116254742213,330041766593454182076880582,3169281252668782003083959244488,4728297049179121278206568344148675895746467529,1030352308396678145750697615606495841888740684520153815889538895991990238252292060167959497637311216195274,665273915421659391786642347519809002047354146590059732939647358249419716635514358429227271458216573245143,37159692092102476203906832300873432,108524213413721982187621044777635611778373124200160,449627133865905548642416150352133210827163207644816758359174177941245110261475,981873342138933371906910622617085846730924689570502372,24989711405600417246976269611570919,117856573160,36348613582981044467807019990554345,24096740695467087333124574486206187,388070205934956382462777070,30506011840789337598651277476894448,38944613459447138651717396495079184,999834466600130817667909504981141722675341968474740498,7493747368080310910407089775625754896253589287,297767842154864438412470994213272983380,1379954972642601642781736483870731659884314607886047070,2901971893439123215611988925883110001842015,36348465030176330114072247071151968,196739374353835422318485967937972246369,30506011840787713942842038577436514,126832664879801548590748746539036116313458812598984042259099183743514986147884556812916579,271180036964461581656322210144965105509,30506011845625926572969730588186473,4157629876378644427661495726817610544654681501174477729748873364999862846173386610,2902234421972507958992662865102700430858145,38944762048520955777485337659217827,68036222405069095049146,1878274002845172221561146838146762106540241623927117571366235415506245638660253141229300193211,11304225940607821445232565801906726124872109048191670032333,38095932765438630711135775832582807685440936117517351843259192058791065050165966738878739470027962180467356793473567325001727]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8437978278988569722416840911295418427803049413822888688707256586122357902138034390015319146018091385970410768919515155982489098645141009188418748073612523586893724698357156176368903190257375439779293137128189782266073610171484045115441279370888056451143114390184743595390128325674249961075046114483918391357660645981091124505908196453644661322884402190784610583613731484222314206996363126833267284611494585990236369051991437992664026224972336682642706367522664274925785357592663899794855702342410887069232377080410558774253186512363236834080993710744492352465963202327991103860056042399603634364344904804654166269058962066613991094661024091434019163615282687169835162232008706891129689918449170017448791823702445433583147949176234097223251779836874989729811574324220607097774011478850801623200144164733919145507742152071710334298927797807100085483101382120571770137476946153745695054253843914211602295308729933086749556510110066076683276165929897130340147537182082311958061805395680712259549919107686742864998396231004041644422501432493580981751938828752590018252677907201694395908436416904247230830241249836175208992905550759404091299198826825944859789835554144000895820596301038975200887051173518240186641052901775644069815243401632008575817583722760966721679219842575830249772126448603079874766389308816731229312286321361756671497785907224820986805172472671050499654132692381509223203040557565413104640825226387852357789387817380582851557282293966181552758197281542123898015987025259721684766187491215868203690256124754580408424591104983756617850234841319228384343560032040646956516431615814361798404149598180795138223477555264400211231387772443096691420543674061495380284887859410574916851644455176066387742151249451047704374586568356400896560135715702329938883144346741708073498424549823540957354203105860826300270278288766122404102239317161616399809210740344323575448760143832461198967697475853552705474004775044754569232688997791722622550930731104442366686024488873797426515546527338678006529675277059264805322104724117575424633851801922794072404600283412691174273496444852613841940729973963042362358876371425151727578263271854608656803357186783522377678409536030339209806978264201720816303965355985677559033250010270385543823412510146467716007029291363036235109541132046506012060282603595237845189640377782341820985858484229668295386164940669439642672472825826650449190411413255558715561968513425386829915224856185871261079909540388415181681752029190937271323354365086670069040341361553594376607522263054420467671603542738827371857520217098316352646060467838811518651921543260635932530679996732818725759549385361720268884277323328924438169062874109352066332338093952121297358618587116378416785092717210332515924045066097005918786773221820781515073784043223927610957305039457882666315900998052668442000331920525323426368967949696995852869486949537519473029219996375185696461834820465666193745753407522748614885724956835851641146908298317299799384887566615088407509910462078262298187782517587064959445405870235402914368689546397342808025700511807355468987205761967430175304868915840919308125566037314999621146361011815454027974002490538492945849475535349732075166891083904320473398914919634588648)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [758628827592738565131769303535293919385459501991325704329033586692,126832664776050021639913433315442075337627366852776777378295739356644716213857466408081418,126832664776050025615845077648911540225941518655888393197017303710306375657956964110014481,126832664776050026941142135912702691252182646303599397851672049233555837684048236740974610,126832664776050026940522048909625900120018982552881835682456771419690047232632196813658131,126832664776050026941061256072701239332798645258338338959651137800288215966604925910226964,126832664776050026941007336179366938053209311228164299698303863511443134821642718689728533,126832664776050025615386750325435869357678558892334477409804517003227821099287138975979542,126832664879810595068791974537438829112932140055346050500475771177413263116684779069741079,1039013190695334286055413731647783864839896499178164495707178071440638740019005368032378853400,125775428271074399183126646861475794294005523570605228628401039184873018394588654547697636306856286233,1030352308396678145750697615606498381798817562076876217920208475463333557793318347095006980635634278963226,1039013189845401818891260252172641246367026704625801119503846727724181101941555986846330230811,1039013190331083868762869079374717600638877465620853728446949341231232694296609321399154219036,126832664776050021639913433315441977233967508609860329032236829437633383620510847873423389,1030352308396678145750697615606499044366466853970999811656771254057776993099779675452116276237959763695646,1039013189966833451471207365346770385781142023187135779509216466546412956958142926937831610399,135618056532604916157410826878159738460810422982672004208385951523363714973760617593984475552582572064,135618089923703613646759004219776384495484713673000589658563359624893042989042479535054863678409119777,895967623866030263477014075294460980186065824906472361848247975890175173342776702041447890887803976914978,125775428271081361829890247630258153545528568344931556420866501099309178168167839026121713354753021987,125775428271074399183126646860813132284900294419772210731069640172730354203254818546398350118735681572,150928811606079036313417813262071502799503650753103061117328547840186084960558009084230069086280849445,135618089923703613646840523665372246507560912169691151396262242263402051524496380034851204024357722150,135618089923703613646796059503105157536668395747399260860676291700802216958873757498277378101751158823,109371047835201809750236511283997392709896452147777649891003282667281510358063973893813018782305720360,135618089923703613646759004223310119073191617168118630281078901768059782193762246626983288800169531433,8511596055689562289316113882666702976165086922078710418008677233972455164626819673288237637539882,69149497586994179975320632209829503335532847007765242906054775772919107692349091891309838792813943790278331701291,135618089923703613646796059503105575415841736582316078199410140505077658334612306877150835207710021676,1030352308396674071678744946634327059614797778459780703500452904347311916907598740320441162566485300844589,1030352308396678145750697615605593756101651029300129569599828101183229886038118030188448718260572457637934,69149497586994180075453172662527501392144563267216635790700756131961870028619211819773805963980522919429413115951,135891462873202791980113034241894540425276542741468597305983238279077601310059507738087248795650857008,1075147203240254600321609776440477904267196556310064362241857211466449392413202058777289108002216853215281,131243588474137588948081533509767505061393462801109988596524730989207753510681146815680345714150447154,348295136550352509404691742079052191857,229281494487936062202288432390962171169612376924322887700651766998579528175060774394370283,24989711416489013764852949767592174,329669233399488596627505512079257245938,36348603640773775629360802011060467,36348603698803543262541502466758900,306417559872168068398484807475072342262,2700650360008570969491268022784478535915767,99752125782009489842670684273282452564096319592700,194387434737612861030036070161658319362414793201919,191842652128767308475610779109054196392589065820424,7871783135089207699740047655433101289544234066405268494604,64284780483442625395964152784056235250158006090193306229414163,107068917050387563242925899095298320969759679980099353473816891,13070501925280988269890563935987378853090425562852715764037,343610791872621556206735088097146542410,5120677323338031513768032311629,1379926835034023198356104334025239893301497057545132367,135618056532604915793123354302617233011926417235413939725647874643929369923737768165285220760019900753,38944762048520955777467745472911698,126052906353267723598321326286561681916500138643471504665237211553941069507409015857143438725188000097,1032592326678756855624739282749417217749919714782411448121014879096431887948654141780529329425076046633316,69298318125188543435156170194561269310298309014485212409537682464987929731434897331381697869318365629393578072439,758622800569779466180495825640591783707910584162302002818262866301,1032592053138819282315877341964051007297698375020620671475345241131906931600010923152949794224393798392190,168454879406279508639664053456330420070396953991562,126048868002777936477629306979670525599771500907960825871716155365016237822264976962880418650693671318,126048834611672275673347107450918711005237444947347648088675945923003980203104127019100118925575297478,2700651024622628262516547352407702521682375,1032592053138819282316059504237926080554905149008671933142433349028486481543022794386331135304890966972922,1595460324419805989095039613636791354179346044115065343]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 79957678010404475716628070676058924141646742546053089156922778805312637472939731094968132456678787715240223434194354152121541633090051015532704841804297496912856878879957236166981525812478202614865059369792659301939089069207148734028804768373283984790882224134673865932891243460665790090787777184809488635120130950799909376226005008733283267405592282790541661083398883743563409484136932375119509154392807138243200740281421594652827270924432645791450537658719341108886531275428306497858084496460904015811562635982242630029493919625383850404951227512159988848876486409577980481357219368008036129191529406965239533280435333191697732818833284914299137694278364753819220233726987079073495631481243315190677123102406543025607297856011144066925164930283622638496750052417871097426776692158265931253745824456275357801993267646912707757011245017151152052768268634715997542632992196204444425655287702087102861093497438362676171853992708007619272934201227835931515989096040211001354885823519123763826911079056173089855023020505801544036008176094509962489692336506048306535106687650365271498119671249995383182474706839180338703136963148646772167074029459277934505950574941318737743463848058659117577513349107880301192942500129007755799085129399366821187302007815854937122571124835695291916990104086305769547174904340253386793122369282714250889623379980686205630410731824857836609154821436172099685485701788716934212772722658645606512407408433311395224429267706348817763054527740389161243254236263966859298790423749367951153611475015929041053043987359069232272253166015012296511465139800427837840165267703880804975579519701150572803788131592879291588708107900194327235625945646443216899835964979995038715979787809308047845174826062094863950573033812004852801615425448106716686002068184273255878805295008878173569879027829863177963296970820376324736286448283554251102297549988641420699914677518002267273901983584932650835511143935742854839535595389051321732939440416520090509266395685988736379637777505005563603112180138675412470774369524907645780186700618282390172643697907124598702076099232948172248612445621541282610790350341838937674514523850235941586406443113183595965036055416242428644699689276835208803936237265190646950148617251077236870579352350448854105588348283566362515177401010540914055542146477316308705333927255125133074568982967487219207718222907435350631909167915062639078880058250641218484363638325302403592981207997890003438107325901709506718881427541623893592338322422540955270769044531131651679431858641625800999743539385333942724535854202234300868939697640215056355101379380866177968581938199583767425647281830271853794753321294825716585298485189962906850306603093125491079578864854704163510823682438292853073834951169925564487364183348592769350203996091923857511337167624013184253903867372433775158708231883563895422747427834237708702486491992668585567255147979164387952529771880589531245547997193765571951721742663376466239760356157667832475466839318035472645694261639187896284237419523176811312604322765977571102546598305054517622713748815482378981591507152934959581624)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [108521135589658030588509201020270451244575123151360,13070693440453224485407330405444037269443691081322505280043,297766625527204496146905902017716165196,297766625527204497327623638917856631378,2069001871613459173593639282693170227157615,329669314667782341738987399898625219457,2439314167963033696482458480210975667952514,265863855375867962913309200400767261571,11062487347334487942603347811156493484757687172,489430664676032717727147068809959347136078561087339685888371875018188241935238,69726994888208894274077611261725421023351385941055271618012028019043307289228477029241403040514284424,69726994888208894274166545014013862860633348937431866213489019989297050444312219803333730695005707145,69726994888208894274166545014676430509925243061025602776267614432732356905640576912629333020490439562,8511596058176178471369570994925037721326068571841326384691230736880714203723440769705675927427979,69726994888208894274166545011473952783755792215029835543909548645977509418025292755850732371942939532,8511596051213531707768801549903777093052143412495636587830304158056749290702961046342439910087565,8403950132529746254323440351421249592752767904305912432129571010873992975019315738540280366353173018166008718,69726994884134822321497572842691678840849731841917446457917903967656164724705445237515661546027588495,69726994888208894274166544109388165694100572190783545833114739885625295243995313245071355633184381840,8403950132529846386863893049419306204469027355698797078109930053636329245139244202507451532932302169247423377,2047279631194966052665926222171700420942738,8511596055689562289326970826595941501923314485359338909737526228384378641542974671338668195683221,1481023850745009956058883831352976476478362,2285681695678124632412100782993700035491853094490065318075123987861378121252351144752777173916,539749802534864178065166094441533040934784957773570086776877456285,1611688954706926798435662228205162447018910,30506011845625926320794541882055584,135618089923703613646759004223310348232738287948556884950707141434920508109489838221849378180856650657,20988882395506568637877373998447627524995889998907486833233138063826643325363528750069381223449072377088042595417021485137864845707811749,3248592836820578420225388845990,2357306247030429951114795391913,2357312293725581489278889860012,40567315194272303165123300609858477,40288013329350044785582,877113390002290948326907131509970642595721003117718790441850215346,13069553010992042246355860416995210182237063697913593568182,2360094886921589697518836663,70000534789107595111627839162147964545408594061249830735827800969818593022700931232429526924855974843,13168797100311467401855676464353956280776284427941039938492,39665940691315471133657773960752300419018636512114282680626211216103974066658991384763256521111070568323374182003887531203525,131243588474137588948081535320012750868396857479797234201441182861704223603307495596148499326020197319,1851276983873034333252101102484588746382287,6277865077701895080676246892997494160414782124384064150488,8807608129782867031042708980495134807333603993252417742753058104234470598140745309837462938326070783293627364,591098938123759823873652313910069873485262021917504051408477106260499563409545902045395111255915853834228037601827816,2490030020998104337380663707233444009620250694216778788008682336581424641648796165152480107293778852595516156414850053893748705827822,13712369094805770461585820088335229264284302585185882099384015867460468082962254492310155604708394482087233841871930610130274701154239552140769074175]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 355894975443345277043353698012447291285906503868991584446293031830793331507453544349629134827580953160953851941561332928194244829945294402091367766451208814601938308664824032579109017272045044117528866557327149777467979977216420608291373104595385797299362782109578551003024667604904585874680357020121170475317423145737404923024434062481799483207274444882074124052160477324918993800633973782999941976200723023179335933472147223685960984200070866404789787941943359365136921526897096479185791161061805608500876960916325502993046052282033670575803345173789793740152133218998251528970243091345328074190032833899050562243839193069898171544641102724300130934668266592954875610073842674088436650310389925596518589154723125464991925082841543792946547195429009757802757156985768058414412910873145287595916185015794270814077804469198364055265727902773214956279063111289450942874669700789110043250931765266534635678548347786632033965373710462780747133926754063029967631886657186879655627926047764240456133732630178566163184347047576373669264496377296081716640352608412511885404386223175359797880351956073098482733828076192010890345113007070064916642193699435988430642158694437361612587372438607758144821550240201516519692414938924909956850151998206714134195424469763668355447814921366977172612322377788813623851266995549177729256114201273814231243893523486008339533720853347014534014426533944458755731794422773516470473583136152199518104080140051727994664761528343129732563827686556852014347432075209093232560991991499146125477875474665225379461356638926167335144268053191297793299842492349358989733102316154214709022447776065317861114788712922384197360505015795467444038035237624942385577659822059972447266417115181263323002679161005029390847275375658346222409927271434664992101995663032408186253111310780938266651302322030379219954953489913662618404642697141782685489607257651990652689885441624410255061641068389271405014287657359891497255908916512856928645434181560782238624310688697300951089943948464197511373135539123861904458983050168606114020776143233775958519192673448385930466705827173591676454817815733809074802117804198621046371142540649147229166611927909615362656169449204765186214530151883657994233521245425488853170855740341160522821415602961945656809059387122127013094195153296455248317737634541542724203274700505456492322032312734454848893495715263099777850194228744055471962187045338922042392182633458382546780140067593632638453343354907837247619267836793309326729468201095508327415675216235171304248867466517419311738484438312003753997818915078187362596142300262085747437940575026996975563754996951752555513529427426022110816587973877142106577507548372570254279184273872255648673344147586228477974944109121512533282623562083729523180810253953911602063777288786656036617304939792555063163684106283857606744074707666781103975184772273275786054857600840417550337362425247961304794972010032885789302867523634634877063271474328038971781519839520551018629705747865397135575596085214615426642359026022494568472660350250753055786977)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1393966067137469206136686692278718388673566,38944762048520955687397951949020319,2221522815901806024761582831198841428778182,290166991311534606006918343,131243555083031928994072728340482967614742640133746782364596790620097344833019974079371694963502980297,43893669991815062738214028346072270,297767842154855974751142071091638738127,36348603679460730148707435671461132,159524722435279258383278575875751976219,4753999269073784573876480515361,16554942617639601275239136257296921935483973837031089268954606702179624606357239506777317511896355,1039013189845401795367237104001446213807209699706161335548636967650966858575262415550853258540,886073374391403111043590276555918537101780446831975726,329669233399488597660252964229349907759,22068687843956943137421666868927793,350923493178663382704348382329758358835,47371563053654512606523,69726994851541251810491025565699846798839964580698388672129949225000233208137848072961645637263269181,1747801901475302159641019831213618345647426,2941454345225658593522458631492,960866085833865469567835760890771610971916631667744069,1388512248159744229951967768179953634843984,30505942510100884899528681235127633,87987705036732405075616722197387228625768682339287801393225044,1388512248159744227534116128950694748560726,319700023431101727580726954712731426137,8511596051213531411309388110532772791097602332764534326893806797183771247593120221512316217302363,30505942510100884899528680966233436,7405904491031576252068854159018564011198678292726416678238,33103031854804450847416890883317087,298432375498543073614266046162669149536,30505942510100884899528680966626657,4437085405367838472087873822050,36348613544294532688310568200707427,25962722379003040868005932969008484,290166991149275260942196071,2572472059463415680282587716920039540442859209059180414327826968504763649370338201082747387101147316958910369300442357096,1039013190148958660112951957134675209751731821747073807759800688683305554970249257900082044266,205712778838913311648423129355998101982504283548446366685403913584,26123742508572972948850,15482310327383114869869817492183654510962496095906148215517019494709621384989843561845,99641389637721814229675213406591775203810260965557271556267382,3179084428597937832759425867127,16554938541577748472847473415959401271543375136551340196665243532755483100208384054147313253326200,14117795170470465304391943615159673,99756051176003617101115190237918798557882102324603,127619518404691382327820690468299185533,15578613939272752863787444742397312,16714607192427305392679946558643587,15578673360394638670127030957251979,1901672973699865201696784260493,111663590108855151976064366860700851600,4437068485128946540528741948817,16588313339014012692884891875231267141757390429464311094856511378930751239695877968105861086813586,16554938541577748509902753210728257051516338027481629136110397902692921515598484796934514972663187,16554938541577748509902753210997864748321954417181919794055176275190248211719255348236614834953620,36348603679460730058631039705062806,3723874771756449818464516480407,36348613582981044467807019185249688,36348465030176330096057848561671577,2069001871613459173593639282677774916885914,196739374353835420842782479635662282139,16020941782597520952248718651984662534786822599698739782772926566106389497120333212243898216324508,25962722379003040994113323095039389,23728934904493757449955574970851504568756608414,4549891071638355204385110300131858758770990497,886073374391403111043589939818092931004295536175226274,107066489577462889866352630024235140246282740528980237018570147,877113390002290948326907131509970642595731883597741338885206678948,3016268536164266604342101360234427708220789828257075797413,7405904520630017695969287008042490345942904735177361333670,413046755310814839438456815484394333870361783832884797891529514407,791538918739162685974868687179129769860105108969617883819438153129,2060145019929749903983484870058,4415972265571236923769334239126186433024466348,312758719854154715506395310140365772321759014091276379719835559057976389289455494968609493483941672607089208843817638915463028141,28337225423931683937711,69726994851541250899864982335551939450785071315688042286239922460673381990523352584994579103092940210,217132918064366474201547132157613373269818411911966268524494704864402964848073,13782334230838010528290103681712073473572223910203256102085212343862132372327805066719,1463443940554863794147647339099551273848428821092980717174779438413366866588048541340314277898917863623397145194204424364643872905648487880826336,29682516695986104658591897873881832240372549879343050927903883147332487100150741623610063899563347285471118620785587780594145954187861171829207302093124388770858083913820118527]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 847402729147403160744669238901415790097079632165882557973082408904813932690237712649922592269810138275159033461563536000053609759661223183475548670795052274126417453656272759522460765641880578193427918675955889209121013672974938950170068694857996286240958641868087294722083087762425262505391690685036229454580538352376788466174551546787671483233287149223634732840107829012520888889973261280237330455512998136795853915173984798245017204689250806256845406281571321032900371008695831924528526229194369428951184687209260602605578912736284645879208754667902721214385948159492024644654870158087350102092403401551515746790565158631064984035808928485142467635385773782110950486014757788863700738288630629653951017081237331602490362407138944792157157297533457149720100047924848244257477385591954414103311138123996231242618369667742354363018261580267185935033805738863329411454629737706266312116223074706325370731818880869458601217233678060519002099138123126374942000031547594705308108503702670417885280714837683416604593099558326264936161310583307045643580187523671883511271526254709235865176438942379173101227933170172229601840051018477734316068772397433250529034160327895060594477007436933542118336987550946961762312687477242540741933694123072054288385603111920216986744111760518617228994097939668520374787233818885850351303589670774693794429678458223136751562648722363140128335344750334468214054730357387055457960866593062619092384367646157497183823577231644683996554488503774853835304303569024355149228495983078734988665282357378493132622724971913745323811339789017495248011763428893930118203605927693830316987388214229913471148538957577488360939198309756893450331659632280591856112373189312235357685069112052338519507426685223692925632723780759659902081341322294845365422510459221963487111339795198030882465965589630810042774811670895874657322574342137597329891798153299629391907554591994247469155447875770861997585903045489174644416395602396742487949793425380674506647038372045120305851515146246806114534904640278968201973275083939167162149545758337933288587424718163570742187171363262974136695960922623982888812056208567494277677802522292425694153018816435968949647377984585187913713625791766033261994910153561385060861725247829445252040601689067527238470310202057306662900855586630330030022351312721110340117514539287654192975759346419503393194756424457427599262054526795954991076843617669457408504486094661573826693157768876403683282824652448042962263586658611262547844688410822664991954728031164509668282831989483121788066668714143415577203142657952363283974825409398656211547797575135346719790072822646995152855069638000260823260594625137793941102310183375841704226343281100267265115207412854280858418436212021916003503792761352736559869147126201086261625791023210063087385670871815360170341271393936165966191738964745809774496960004420291683220129753331312678288186135020904517315783417455671541420711858744899099699880307255046938960022239825413762447552366020924115393756679516389023700729962323791396462006260866976696606150638591695034356959367897873403128329366512373569667840552744325635106286166723609044074864785437720501533647165255706615831341562566420036542453019875755175628102930760201986327773542715932029659952166380792723581044601)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1039013189845401777274170926603234098744009230295140766870298417196849617593598228513886936886,1039013189845401777274170926603234098744009230295140766870298417196849617593598228513886936887,41378651200960041708103350944767802,170161873746808514122800793972367630141,2535573241235889011043306938177,170161873895381871609844383258009673539,2613538739826702781271359955213747806216004,30506011840787713996916020431527749,2700650360008570969486398046258649544171334,271847815325297611346146098899958046536,3723869933543855745955119406922,30505942510100884899464909291298638,3942829207750738155420941276849338752676070216059009432957713648761637215041331024,2426600912420661980761718935068863732584105675793644049964746120732501,36348465030176330186134239155101528,36348613582981044413735236354482012,1393966067137429579963218947936612573814621,16020945858659373650888858518418506079473120562371993861578765794354963453859047013264200193646431,14986323062073330168143909145529599914160593283576252916125317594445805600599097444313502052360033,36347989618887069809970804823990115,159525453523056005848925397008698351462,16020941782596671019776126412364348422613822064739707393094224588215401359510107575801460721557353,16020941782596671019776126412364348423618207406204126849780931774882669095203941240610414903009130,159522208010750405368408703335570087787,1306833842055575701650287236786901236850541,29202631716728979727723721038583843935751916977338683973352280298181307137981697236849,4421618862226719008163840253543564965155267838822396728867456576233331,8544987156873485731357360995591331719175668001727409648536197771845863243159989390652671751462773,30506011845625926320794541882089334,3169277634155644667994081369979,895967623865973225472055525123251531756180439979497727206516842608163337887349987826322826248243615211389,19473024822604545922829365864996735,117293223368391777464451261618160840777972842602372,14318390663914221913929531209240834822698540945,1647138433985255563558494132840681235332160165597517523722702991375120850400502397454196749648792148140855754840632091402982949756835,2572472060214820866359205643735378474193777110371315663123789679563361827035010087254498338880344502340366852715385561087]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 26522931538985728852565442494147656497313648733740968310087863230637030063814050712508703306028880442061739209689572765668742001261082901307508442324917963894221926675544691805295876795479721370930651183997419310000637462426253237158439294089346953381631366887352901372765951605555890202178603227651432618058724708684030749569213492427419589665103387293871091054863451660210865101446890349919894480242997049843014581905633843736835760037333274302953313168583623539828059537697978555560970623607995734391329551692023757932843451340512345044264760884885707514578547449249655102179913474182034451483121033746152586598883072992908093061204653457552446958640521616731615899233757702581335761980956715007102065258698147336838614879847786797635083701220524173460545078288818134055034760867929466442804490432951486245675286209115341104888789305281331486826725551023451869653701529592440954955163330948471144162225854492644490683362448963981052273929559090302857413335959176068924824651859976758442704826238254360854878773832702624098777478855474277826997871116583955773134166564554448041727537686653102856578197317598726090630296380076604969397752413658739037354150037669474927837890956364076583492734460735254936444063336180541553837329744920265372902178025139134155747137994991660604191647194619553545861463397857390374415500812071398965254744810014232874544489700269374185003958500128363549521664504361377379344629988890218394636653177120391896992370615636259300599386300383840470095275623042843489597913793383611038041356483249547777877164000471179082660500653155992922926233814412205460669857573826932070138361321375364631400919225946239281221571919479307013378043497004326676721168913677225309345188240803531475926403466853226427456414288574196959068477027591873331130161730115587985223881829297197491917387998068755539894706090467006044046792470001277777859567569611616944174328003745103554427945110724346761282606716651095445185557760046229540944249346340218400112069527744800232582346852808212100705099406460799660920956214700531623411764409201886809711424671799240017340287632274823909176425123060640143204022411281846398565872950290261511357860489124078519940871859104954676067700061779694925965392833183287115868938751163118762459948231823523845858811774068470719394235960192039156091011122376570003473145963931331801523425725972054162909017160842038308892031188975085172492313475588865798378790954693424671181092353494810304519658564984211611670716058337881597014939742863960854887399657787558796254487268723436854791055061884541325986916584844484439247861375593186572978966773371540310544760632792116241068275140831370380964981729880529135734376347575961413180654261803003955037909110927532697343857440531866316228584989632974448378354639225134723309011484258519822395375155422551419005629400087262386313353759339029645315974330665035354542075696577528064756388081558634365772)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1725642299476945756775521221357252782908120628587084174863259559632941,1039013190695334286051880037518227096180687997809391437154885545433123531559030407770713202880,149552267746873249701869218458324345027,169496042804321699804862659129668706506,30830500683885788242436133570355403,69726994888208894274166545014013862860633348937446831990255288435179456176999234541455007444245782733,15482310321955360673382418769966650996519716947562758406300531331063990647835602624719,159520990511529894510349459278980751571,204715715923878002532706965746575614166,196739374185455022580409655241545621720,36348613582981044305651044321108460,1611692281590177662325123501533747587850734,196739374353869270913323656240739656175,126832664872390854879344830458590368154545450375678606195109090489609376191529287633969649,26611719850481367339888204340011507,19473341706235955081958870042845685,5885456414712620536888916261027706376466612915606437274111]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 83202893906275451047734208253488019895047596467834209143802794520421706115852467792161066708701408434775192414743862050346307245954370447296862633145445584915519373042353418373792876761591733101552688696772546808204154558171940436779945007866410953866729253693279216564739999397621600064215083527018455427644659711927020296251208287335676826495149145947130210410555042871243996866015338236100000044267035592161137650712277033248293818874454569730040252791037837128197643465980774945308244714179319388252753912002738122407868937496923687263619659036229002785745499829819114658828801295740902711345635348843856383306619482807339218648273749496429811819343041181225848732270607345273282521451948330750705832231513867796207535847964682350442783138352253900047771883052672569804559619452849374408913977444111787376709835860791973685830068611035939080156621522064136417858795523751852140954448546804382297885183340311789145988817513849518737470929170026767034773718653154849910904343914789852704095392433030464861612204548962362033632241629056725401519270272083621893977587742183310076380695763585709024826048231207836224559949492904874771679122630010462293111004948757025410989516129666204490678201978461759841231417474077090679857306464644235719790716118542348851052695846963911047155581008320187922874980709043573111812300065802082690321386136425037653504958504814324879288660787674545700577981443938240249168458837497267872897490816874800615540063330108218012565696197677187508945552009067361042740385309146580007337082799650928267086152111208323737759999540498282057805754823638763357794548432158719779052330702821784592233135265138610190648035485777893621770126884236924307564541337441233271118318625887620451904861008075559841320007451442167049614098861320190014789339310142025947796538637315069179948790433568860533944715683963952700019782728120273962375347172120865883717932138875767997672624083101722345418046527503256423404327704111899339745652905666514008379989619698658725713925913661375346745035131728006157613717481920466053595170942740268105722891603050630861203260087107130769908862650084150662972552280143958979864994857724584225295735294227150356874469611998820575908055328973841652376868829184568469472389511229852955274213664894742319028055409223927511784224645024891705382944125848502014671945756614188451527748451716700097388864763995715629766937489528648879879924706130155296137901228229253902996468414418665581338765761212338819157901910534804169431954975027171877108089889038707597767748507480322188773719251659623972725338795517885865761478777880455773188152790072458770640539865148753938255503899243059004319667653217106234526273028902134061153659673041307397940256792954725717748274705534889396623072228457072277581146287420706880750701887698995125595467019811453195335077980541699531567459125448770258138218824111389592615128136)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [30506011840787713978870835596468757,126832664872390854879075222761784751722938792430512307185053550029515110357369941125079676,25963197756447100751516811624718974,38944762048520955651369154661360256,26611719851690145459447255248675458,335793299806659074549885967408377896432225484284271168714410980125937292973869240338014380523227459476567978915037330445365781127,32453915510861569230414072198472329,507523178268833055947844772471844780921124563161908474679478852868274520498827,895967623865973225473087590208851595799180978519024876544401171929023115328953331087123121347489526030988,329669233399475295786528078589718864526,26611551472499923282298785941791376,2940209146320842284436787560927086423483027,24503042583965442486148619364934292,2177973983284185192088931905767614252425877,364890610667298150696040607894729400982,401546504414265233750728806486720291108759901489477426010223288988,2020866521188689999126888413329548830318493595989951265339588973111834581161645718329368879796,30505982130226771093715440998556468,135618056532604915489566489556791951937148772294812790244793191759259983582249292523549810950248964926,353595011656118440685056017081438380894,3367464108536527704703445377889,571203541823825910959723495409214125013408116303756381800575158375787034793102605802687405093621669667682,69726994851541248896450621998195083619800795447235886450265522262669315740927010845886772615806296931,571203541823825910959723495409214125013408116303756381800575158375781717637690933187341153765329236763492,69726994851541248896450621998195083619800795447235884622362624974391351785596470766397066466316886885,69726994851541248896450621998195083619800795447235886450265522262669072381727164114691128132097909606,8511596051213531359430007568139048293432714287992661697065750118944256809765194185351204402471783,69726994851541248896450621998195083619800795447235886450265522262670045986905740966286688596124607336,69726994851541248896450621998195083619800795447235886450265522262669234631100473013933626891394196329,1039013189845401777274170845720098668631923130858479211067596450046620885927399279105771938666,69726994851541248896450621998195083619800795447235886450265522262668666703819693992433206302959838059,371894766299277471010935108312897728078574408144380923144489226263539592902975987599265005421442488958406741410816876,69726994851541248896450621998195083619800795447235886450265522262669315740927010845886772618222216046,45397310339267269410514539588976773447091602556687124407286267529789211006690658480537889371227518130486572589935,8511596051213531359430007568139048293432714287992661697065750119025307212762403267226947117228912,8511596051213531359430007568139048293432714287992661697065750119755473958493863402489048163525489,26444982706127879329518783325116904199382194795891526154580915456937799673122001203839825300892885321816354895405270677169010,8511596051213531359430007568139048293432714287992661697065750118944197386224866299837021578961779,656327998529500117824541033861548089015921811027143621032729148887893022855520767290021438476088139961397473395712884,334955385490157646749390113044751739014584633822922753291460688667972735609120316558158798063121583800464130646844277,371894766299308831266783442060467347777045302852405992008548783389821934496462187840497275989277679976334075321492342,3046561925523681042521580407299258188419681551518768522399656946754449539303618343388213236085788182748968423133592789879,69726994851541248896450621998195083619800795447235886084890112929943586209817679441382418385937212280,69726994851541248896450621998195083619800795447235885354139294264492127117878783397523950757163934585,571203541823825910959723495409214125013408116303756381800575158375787034711972967388080723397832664523642,30506011840789484884316310222447485,69726994851541248896450621998195083619800795447235886450265522262669072381727164114691143527945053056,11062503686205093290140650945922930095686755201,2429075287943378129087971394300811195524091479493074682665534082600144302943971920462891140971363079463863595610711024055111450207111,2923872924840597328651607569360796778832825,8511596051213531359430007568139069686197212042712359791901036353515267720738595301633850802807750,69726994851541248896450621998195258869327561053899651415253289807997884464674718777927568857680159706,38332820804573446453437381106544123639000731441521324896930336274452382659462232014466031089709371411470345151476,6426134485017726183555827054595352120263107839666605963042143636108440490572097488204979122131491942018917440933232398762661451887705520384959700950994907145215]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 974606640601747908513996887289722363953287609364940076609881885970977148003268951886941813875259573339655258119478933566302392231774278948301992298104137060867381256792021819573821031997421825511177166334494266598693051501827925582369097590583387605200294046400998434133653502056735258657831294678289779359493303223354944143008013757978646755811900395428627007349258345328709218452003833317950008944110146485143305336803608048907324052315989197969801121259751245292944029054347967602946613240476907544108404767237619071519683406609468263224419382174205751463051980005502671882891464812011915829124615105707083934200655922322337744153892685244642999492843010056080363687827269587567840944396582451461713987608986341481649308339779426321084775344800188786744994551267983700724167655485435316626526270928302869551088524685231445553599728020597125768925200876545464611857647135985703158243227041965699526531500792373676619601827218033385159290531803753875012747391964462995945147138911061895143574779798556402540402701564501106185089342054248022640293742114007442150781429574588422296434427937263371071066078892115950121909885270286749038284310042672391951108561578301669923435862717684853252713236411020309962527247489502594849569301444250023203335921701457097052177166366086756011725265705479910716451563765258450310720404878197407827585395670739549575582188043283547369307026099062316193650315657701626357466687906786711135211405979817954398611569749502852351183584531445499078371482393604018398771961656274336645069709498897966112139039857481928777130572387344738308301498130254054835128519841189318065981865575211212820535325806362535160609763560601786381531150092225863816662354375064419652783080347586154710840955952226044228372476959018210702476382531993603235324859824180844885688059030002393216457245323891476035693019595668768701602978327234150493443708544006304038085361724150204146428196440425389081150090080492839724995493829697963353383097870890181248419331122922295550280412212826150505643353978024330757709017606934076164359106106061276427145328905440692339088165041195238745382792298060818195672727970304151313021112621729594788962213408592227774647125602110469075551487381583798367563430366128384451676585240323921253215089764008314131027900710621162083484618587890881001473040929715638225250196614523054524167278062537301541058793710974860666222163049958933765089332209487556306224611430521355176548226352177625405380922001308026664251863261051624172810249038803227921801035377442898888840946400970388971646597493761838354958732987242587198787981695591369017066420320761537505010520985041316171788820917235175889185682095866635098033934879715352407780842386603817623841227469224707350735685836324148295510227613979048764704943065240417809595818329708818312349903890094681759186330944727374908398596367077241235820424773290317054296115995211619038494374520922191295891507672272176054263823981439816859847848014160070346653926862604371688665625012351652635976618579034434761663716725)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4753998062509238268276360881180,126832664776050021639913433315442050787764967124348279713109677337336073275974293336990749,109371047835201809750132762476666454565329709071178828021253037261090879703357004015705870085530952734,60127369418424751415975881830703587921258260969479025215695837084404027863716357973852532429235209526725847393319,126832664776050023848539685547051539771387902796162272405839473590205915353425587835348016,69726994851541248896450621998195083619800795447235886450265522262669315740927009222411153547664139340,200602340649638467309850074452056441200032125428904,1889930459885634139388405455588823917329784700882436448905883055724868569312699561,126832664776050023848539685547051539771387902796162272405839473590205915353425587835348138,126832664776050021639913443188871349905423852311044469182269907528904258924332766344619179,895967623865973225473998194015477260827099901283719479516037896118979692780665824290235607864901510472876,109371047835208772397096444738093381370369363171209038629632774072754949285122552227903717929807619245,13350957987695533416776917881347337977282281714414146615488841016162673730907360653130979493389486,7339766774710052663082993387537059072971387990604806405097197143309992533143044868826664476350436720624379056,7339766774710052663082993387537059072971387990605208237687976506295764958600339897097082778698186238583743665,4991224191936219435176105991672750398733982947810333271197387069634473597497090159504108678076809115043210418,609280296867214286520520750936615038907956902808878573144212288768294934948724094675613114601291382891699,609280296867214286520520750936615038907956902808878573144212288768294934948724094676351146522416336970932,609280296867214286520520750936615038907956902808878573144212288751959385466264587933730514269072422708405,109371047835201809750006777969146915497580619893990455299343329092040613902380033402815209062673786039,30830500683885788242436133569864888,3248500958310695756813893379257,895967623865973225473998216252082406301174475685344714149383863693527955311341761996113709366451904816314,126832664776050021639913443188871349944337064245012300643346974755474806835156033753687227,80118163882995619851628544172552256971712189605426825277943583261457991786296198215328424203611206493492610180285,371894766299277471010935108312897728078574408144380923144489373383111516028273722893355201758631632395049021288326334,7339766774710052663082993387537059072971387990604806380577268489455770799409492434421717538450610765686744257,69726994851541248896450621998195083619800795447235886450265522262669315839967050134717510893195863234,16554938541577748472847473415730241724872594698296670568425576672029567372616789188057932566209807,126832664776050023848539685548256792371377851390545414030530533188617972016712740969227537,69726994908579254037511405876698319744727130547961515926914650941540860670543047539088374506079757586,19489287279121817907780141314746979193792543434166773346945225349706175953684358341909,70000534789107595111427735054523805098726306653274394387976724390887636515977935675977603514416342294,573444380992369419152816005570277845508669712866392781481899734007025282726537403473001925020749637199127,60127387775379220124252410606555345791046667742890869984052481307885698562682494558081402603211375818481397245208,8511596051213531507661977508527074358326986053491242146818071238962873228399182635622771854517529,70000534789107595111427735054965557313070033186280199964735472424169611633429675757528408829733217562,8511596058176178471351476935138813321508285730672694839088645987194257645645025140936146986050843,1039013190695334286053646992431022283222864133965988999851939043047592706588000177309287032092,1039013189845401795368120594955094035049008842671629214343635565671100417146372917543961732381,69726994908579254037311299051663307255859039905663482064390204489766624422631177619805400196620330270,126832664776050023848674493510521402965108013731925641801449761101616930666577519494407455,69726994908579254037311294529197389072487050296015616725297398414843154882375001937789127212998436128,70000534789107595111427728721150073459059028241345546881188872000032390421767054104197574593439966497,69726994908579254037311299052546730788247227685113666395304977040493699103333293265201394343085188387,8544987156873485731375454945313611702580703049714903738707621578625960972068884258222111484650789,3564774379483518051270954203828078457889225929077560098633135451415962053308589351,69726994851541248896450621998195083619800795447235886450265522262668585574181279090603605335138739588,42269779694300111129762071652246919,163634827281844225438047583332387436707958822964239288007754538340032535475063251340993935,571203541823825910959723495409214125013408116303756381800575158375787034711972967386752395672948490478992,8511596058176178471369567792447319779800135991073234223458890626519804629747455037605707337803213,163634827281844225437777975635581820276352165019072988997698997879938712434819267899270653,48555289535966422148607]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 596430207354804870140433098760039929778721982202619649736455906425425089089062238997002914504141026266596688851361981529186865890434632739897252201608438798931395007051179688836378450942111051035582842820988197249675387267880520099830989916327907586239577803493271655053229272637614657284546530063489960644784836964866086592237063238200432833599451986204651468468248956596423151478240497286835659403893872850010840231124431806380222296815772358314798636108143245516258011631587380884538260800067906336111695463972182740466782510658777294929900709757765683527420823416423284622388077298844464399775835046041201920047044798744429451420934039476626086358825007404527442207739945473398894667931398906890018406749267486950670514738489433242338120905600686039301211193844543340775880704683829732487539255575240445876522855761169023109209534609871065168188202220066637295271036148180781326884274081446861072425130289978939600208615623522196553258485941919105503616302302854061091181016527336428859320135993604787446766756353884844013240194813682419545982916920430037892173740112905910649829232444709467566527521864236514545058051338051467057295717549496131248839624213562829778091625287613162254132451891653497992551947900609266985966683113372517807866042072957742893832827974979301047011745518432912712590376417619700388691465549210333153301110548659524422299540579865525352840519048231388463856887899399706973297760751177898277772494287114737223121052053825286947651801499897068434918986066198718098139906369386583617398655252631107483748659594335108531656564675771425918881908711341113308844689311420521777473647050653502495827280289999540499782642655498001427035936099554749025529527308861615643739480662564622606354711622975784581084494779801269996716294749009261163765104204022077782390598646183836772009416630592255150052574835142705420328586211652544946662791975368248527596374819976441148838196202950994223606990605802523236112865090467364051134049934380097856862717777662254680963225322407775763521900455826701592098829851275582343570379999127966674099994078672852963392927022891910357180285959664638704008917778256645118175999662974424705103113737978836186650912768534691407334828004389880324963496605236613008038034899340542359472114805856727822163706634212388374555672532745206978008415349358058710470498685391114240839014079756371316357202793216100212908099428276259509098387454230911647004874867471541580805677195621388611115468580590241898511501182600641733519997447960964938317104537741505459243642008716366211960701958518351612922114637086312916312451737235684223347088078901101275237090338412791826475443098380869488006976633066471251634683999595910548084195257717998809500560016864043827326079867115908821569090149471185106810740929314959414408803672528217214958014153145384211412048577893277258629312367412534348061966898234403253748133885140275667642161435005117021424892066508903334866903497256933161544462762325441613208130790812151267037054594778334336955027578470575681412043949892689837692680656109815377543318964533565227148755083536034818452066830471198143076492676508258255656908)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [131243555083031928994072728340482967614741635748405317945140103912910677565284280245706886009321531131,5003710088233039893953293076245742627203308122378388069330924311229968667917259339535495349429054241007171801994563266303,1039013189845401777274170845720101480920626143056445550155056019392806610496252917092481869605,7339766774710052663082496064315475197763585849584240932014993618069572057260973576744578572141678821426439974,1110983119115099467690528793625928821564972296180170682734752394822234172520725522498607001534827310720846,1039013190695334286053646884583005480510271295310134355670713029329999147565582890185930155866,571203541823825910959723495409214125053851327715552198272535073855295114910586522568776725810023411853147,571203541823825910959723495409214125053851327715552198272535073855295115072885423151096734332381244270428,69726994851541248896450621998195083619800795447235886450265587601537685416461125578845502487214008157,69726994851541248896450621998195083619800795447235886450265587598878986006263067823979256614087665502,69726994851541248896450621998195083619800795447235884622362624981037654083221419672002877944382990175,69726994851541248896450621998195083624737710902777367953190316632726454387524392318764609287422584672,8511596051213531359430007568139048293432714287992661697065750119755582905681129508920734622263137,69726994851541248896450621998195083624737710902777367953190316632726454456857497294865299445972576098,1200572908802154598107685513006684328156821787313219392582078445772903463201666616515917351564146215331683,1191613929833443381265455743884410551044335205324280794442478489369048295716945972734393841591059786868580,4679299414620781862582054874392282112220294193548505616129476254163414644592966276744397690139111697982531429,145734091134719382992677390889279662514948346047548271238564032402181251343892971539309651907047434086,145734091134719382992677390889279662514948346047548271238564032402181251413226077548337946998220105576,38332820804573445018272193531021575062403803453524968710829916405465631999099956909492742466821017171130654500713,1039013189845401777274170845720098668631923130858479211067596450165475219842759926290541815659,69726994851541248896450621998195083619800795447235886450265587600873071418566246396229181169102595948,1039013189845401777274170845720098668631923130858479211067596450165463129698885877280113010541,69726994851541248896450621998195083624737710902777367953190316632726454456845405084829793599029880687,69726994851541248896450621998195083624737710902777367953190316632726454476665746996824951063209682800,8511596051213531359430007568139048293432714287992661697125643804910249808776950616874941751076722,80118163882995619851628544172552256959951392947649367801846819932604128663095893316783730553301189578856083859315,8511596051213531359430007568139048293432714287992661697065750119755503673889919234279197166905204,8511596051213531359430007568139048293432714287992661697065750119755573002160815225878535429269365,9780049302123488751419500021063507931117210645193704257561472566095946250347781874854635328347342906195027830,38332820804573445018272193531021575062403803453524968710829916405465631988203610089527340940265205890745733588855,8511596051213531359430007568139048293432714287992661875596944924840586563781039158846701197961080,1039013189845401777274170845720098668631923130858479211067596450165483682028277265921374005113,69726994851541248896450621998195083619800795447235886450265582157020058100075138310679652901419329403,17756431249282410461685892103380122051303613265220534629412200467930000970271734403388078572021628,296512608365175415989126821970087104057147258511302844482572664966634306810540652412310486812660727847598949852902755360707815293,200602162134785855818984475857304608685577465374590,199442100303348863673235105198958537195191665821648323663467944676340019259965654379374483,69726994851541248896450621998195083619800795447235886450265522262669315770642407934736215498308036502,13384336861194500267932504262433114478900145377953776633361601920780390808538348930059753845008308,79967857157698094525043617414357739390199349264519235330121553316272743074975428197150981900492547158645491738559,60277694500676745450837343828737605578837413276372990731198988595930894616681588436614193453727995783657876989934,149244159082701980302049952863043967491807023690439500305178010405766076784077055225424402324545876838645369485254575438860094251509903108095]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 16412044610364890722600207711152354223530619347813727879307665725141753318911045445411267391403435872132870431350994566539455101191565223401826265258229301734353817766196041697578126069531869880355329572639571386438852093890512384140103212890709532297512600378275924064492775951017174070811341373956733684574505125378553076492560687887187108622877551865196542343786180108420980055880862702961691617089358317126296045443319759734447813420198710440666954351769110926177744331293990538577873150555763665888813570781828617724308380057688602196864425090640155321643700269571905903456470525050884197322823299368657487913387027902836574116116551460034650922233023999219891800969038825464237846255922030147571288009674771715799076183294787626370480624218293302718149109376962960430539551853792837655239455197385525159561675084418311356615256842194975010880729781425170623599953482568141025055032184925656840682525115055907181241116576288814275245890692138211132106111606104235567373829496361777573379718495885081145378174878806153202532868409088181502383557120944159644240417811856063441482091144413268204565118502204272450073910563945056486930167969071349473332420205091840160132091099207598573121323253270170428198487899132551671423513807078835368898467329645059883267775950219899729253138961295173395473186440838406924598513311700601377440458622297736621038584433248724699951370540825125045363877672383930838796847209476676752633980278628944063589362053109284773461992858413279413713358040158751973481838279698689172391634640385647687951550579645725341650554677931044589246335398989283425876340634364535354942255945512480754194280750949779397683960236341200351880374341807923173320667153021154980113659635587974356685248202739579159395274858349103266341379058736292816071503995204570382682161610624795338251903465814034245341599405529736005880354825420066575650354820384774884904670039511865149290609640052938434908950414013678251062821769824512486263074382269803876880804622618288584157077225923030424287079647143029629054543597630265619035725845741220421760531367869363234219485877805952651683463577132754903922688969315474080241013316234781795013327730059381629373975655543524290723741636352983938336361469572690013714624543136652147989679712081529454387346599978466221371777636900463520569319379384810341697624006988039672442929420809646719318216665359740955050734756282057953445974063686316970802264714579014261686264565934150117507687651686001702198873223544021691792447582770413705792501379016633313151626816650707817602910860750243726210199691774763153892730638687547988008524898279073946696406073223628422778170408029134925928341301164266238519048143098490209360857868656856363384827395300167728594919854564827363641511269664548038034710419054386991747767422864091628181451087007094218147068471988793214961514307479668087354679001353766005151199844926036028842590866997328523556645999052089076327680774671664577934081318964107322968960562745721106950746209733854917039209879343425295932)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4852120689381622572848586360347061124767392590417672483442438469346496041178816772471316954213805239364722149554009516125,69726994908579254037422445887172435050427285013313717312233247899498005327438458280920618253714303089,571203541823825928366522570380862422380025266708641727692220257611755117188511273023408745784041608948010,8511596058176178471333382212313102710891626548416808344243752257299325153756066728059078654929196,571203541823825928366522570380861870213344412357974315086451804135354099411843396312619684160921550301485,69726994851541248896450621998195258869327561053899651415253306143545987720317532014436431414247401775,69726994851541248896450621998195258869327561053899651415253306143545987720317532752468352539201481008,69726994851541248896450621998195258869327561053899651415253289807996505260810790131836099195287218481,69726994851541251021304024704695052516276791484900189388223308011206839277383843762712057809058507059,69726994851541251021304024704695119919436678138558576024019120042462740106128712688070015828967401780,4679299414620782005178552896560020440787717426036525589188213179476820782381821181838070585130729108312009014,571203541823825928366522570380862422380025266306784616984203417617595926341048597658168498208568711948599,126832664776050025284102925679488807518903910215815735054593092385747309336287120474614080,69726994908579254037163067083268937407623200201227273122138464111690386121339621857878498839988644165,8511596058176178471333382212313102710891503930813876113542292982384080327405150659928142270015815,1039013189845401779083974555003856232048762900696359818353402201614217854776730464014980720968,8511596051213531359430007568139048293432714287992661697065750119755493770369604951236997973911881,573444380992426462627966180060990031941452609955695512436895778540135257118037503737528314476447108540812,69726994908583730371649804366796297681933631630611438255966243827585774831871382487319138198284773773,8544987156874335700921421812632884771891032020089802278514103385131008512450258419561126321826191,8544987156874335663866142017594421295112452739459222681124170642696243400939387125471824740198800,8544987156874335700921421813050763945231866936907141012362907660572384250999637293018232280689041,8511596058176724861827752964148861120905347493716526270061663957245591018053049836264169421253010,1039013190695371341334987914228163345377979217570169020825442070718640798520534256558798907797,1039013190695334286055192875764688575520317713278950531326194016447891557859776090456920795543,126832664879801548590290427445694555436949473342504708537647352288331796415705795438684568,8511596058176178471351475499427285252267579433619186395414161842897631887985283691993974819629465,73358085895324889520224669178115303716049221722365494019058103624730859107199492327492535844804033162801236257178,463012056008610715676722436179145993465571366678842282847911925921389688555491232417899599214231072918600037460715931,9780049302123488751419500021063507929681566521929854467998879386304214930676011194577946896037068581317487007,16020941782597520952248718651715054838985591551462868581514855380276330536693396325750752535488928,8808060558220786947496722968144652340228370055660377109385419093723456063022404590945852017104192483862096291,571203541823825927869138625568193726191176785979834419223052884928922805015944152938271030681142883887524,1039013189845401779988600252170389008918028824008964799916348709770339871581603431860121217495,131243588474137588948081527177498052837212674595170702027701202670744684852017527092726320668981963228,126832664776050022412976445414614271946045471508573146834931740152195997310744374259329506,127615299703113955308151264235024951779,69726994851541248957196090109160273885880288933654994541094855351223109334732113145342080151044860390,25680894312502955256295,4697656369089957537028035758396189476415950742615073743636122374647770605780127275049654602144728320311405055]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 10419589280657608167494537713025528663942208106880407824360099220702143037182217186354782494876845156951138725972383891575229511047844366522938909406144960798792222345014957370317043140777944085635560023896817424409067834770843145321305887573668778565387983183791935936996565035183831040868993779778174268366100829602009298813645330926249361824619891869808189629915975515521846913701078524534513045706607366714363016205475385196057235062585945481183330305412990134918109303344545704003832869789861358580808716835672795736629731607565436909649027777686433726803371184631324360125269033830834715795705061506246001219257313915811421169868382571486374165949642448762366615950366750171202602406824431312019990796845215257780496730421338307483294026471481449229435322727766692041724262390377665144773559025042544840196386693443983200033429204494287078784714576403446007578534342373242342487863870415726488695502183271699888241200170714591239487455165836776555594347610466764172287259190551253206067985524436586262458426256200562973082218444541142884427561881881141835065575136212207073886613439187116718859000365581751945326823067961861520185559093693201340001400654102944520475862813954190060015820814173025434062391324209259964901532085585912349336106643212305981271562222937659591233469582432893561455373432682961643440343476179323396441865410569174985638904232393553016836567236984327159283029182739390064314217387681770427857185554934867164450022235643931617136968484804752878077571974547780330286086156845434314691703652601121473233003153690843019070612450307089401051518700689281647068689762035189251987358589365960621336422801031649373430834224602759313331898036741175655022319424118159697762178501998433995481459309122179175946547229512743707956535270443957240227012409827015870144690295274357172046891835872934870982344705296971941379570844958858593609664277390739508631583556584563731725042723475058243668065149115164866740465052915712261787470260427429227665285609471544518127848869552736943746849275349902383609039397495471294900029830091579670083985595475916595931877435814763859980508400160939523819753352317877800525477080979569142639355578987219655859488847012707580788855799737418506691830865581776701951875718428960895778912078057209537438767107966615618499785846334910850234524220131234800332218961678455170249530130090248604296971347690927324794629390347344459325473987568556100384134758151883184599313259471201675253667847272641644346236545319968068728935977225330672680742819263738938524197296538553618733152124994865936278414037074683798556096958362088032687186416592015540300156384757344831408531015087756289095818664937168948184690260675477334242490523330117168796696051062674721217470328486741880821763230024328261354948505511452938374615908679978377707870482527296133052368299392118666127640827305542819259810740127919829386477276243341578123327589218256230212580537756951852961043223112366644464064788729466377535488359763227496707399579598090697507514500170842314563793327982315800059461404812140092880447880038664)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8511596058176724861827749540842224962650872932725630263730407392165935899710185675240579482626785,15482503024420168657215996483016522205251935096563045554476307071399445669474214193953,126832664879801548590263459268893294763494818533121586203654546128041428823602103194856368,8511596058176178471333382212313102710891503930813876113542292982384080331032518666803761257753522,56520026368238612753506156760149657405465254721538364605384432996697468240799872056626294187079794277246910442419,69726994851541249017904492991766474056006896590783015887474093740627589064058849544006473659264904116,4833217761362263787715694996405,15482310316525397931552249129148347727922413466487131090623635709880772236374558813110,8954844469644151552761800436781644236411636205014217676631322360935679065354789607191937624635902330035874744,8808060558220786947496722968144652336584180563296330377132302437198988820776915446063277614531428716862614457,69726994851541248957196090109822868531320553070721655819651187066335428478792564741812428947870297022,15482503036180524277230862153538177700554051810365271873175482181337293714007393414080,8511596051213531359430007568139071331701769363918401946870220240337335668209327328499687170878441,126832664776050022633832328511912313185864026388659481950925441025620829269076674294688763,2572472060214986002748069857175687653693033484924729634619701970929845200388227439177279025513756600221240834850400873471]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1007665905015083539480707332299453753519050737281189167699949168355182344062134144476105874629080205953239723392011157483769215206717012017335624195510937058785414102066392552700787095057011970649870071055492851147873983310433933220262129608720138814993692968055517187078224841655235429060992056278335278720934314490093123219939195604910132599409690096308504286051485912206273628138175907309835370232818553891293739188078002172413025664646137415024461913873255012676114152169418278131108230309505919655161161831125129632889496295828204838382831384979216086722381324324104308459350720672802850621011148075154720293515413450337291293377491455619453927882520998462179298866765283965202220098874311151132600347398998486260343106114744252624739730227400692299388319720699570041737207172579117529894083086866164851284520970634619360621454135792811103174549260578248049543280833322482689238036821486766052850421889237318914661476720490999163618468784808153711624369603694880208328347327939616345140087240056389178403361543738219005758083902875299309144175399280013094895911722418933434240797248880259036189250209633545783402596009572511413750026326089327998505795515620091804749762710370850462598989903013322735184173473848454251495265188433276227722120548339262877649878999257874449268379799063235647831449095798064120843283017131012943566585266775814293010571521553840042503812614074303457851151155523610372294951884936181285060714347147895307852268493054436829999849369363059663734497963454155357528036340981033629572352285591801306473025160040479694000871268833660871687505390529996561122035106176915072471288280250793513548305282231706717769262786332407393087356600164457368735788127065877509268901042110851607104973428502132365698331859381681561965998184422115984182446219584509217115286890780565943910771595044359090030555739510335099086845424810295269776643121161303696760334292762580411783711111261268403484367394942444315297162649758974526007684878802722045973124742486978913723340561940057511822131342882228840897677827933690118172753049518788948696954049241251895251546365022688162932765105576182372516517979566954571482109285908501285678812111287130043558491921696129286761826542845702777927405106111947664099392473794273419155826108059731362466138801942987984504974508151813002673152687725537246157873902758522830545952190547878801324928187998994233536754459762928738655771954704613266855174821933340199334744014115863484244868373013515870090175542440614577069041175124538982816853387977572470334491338073687201450161637872187118405994741399298641309685083786009896444476219895523357851899950517255565178419027218648418751823018068096249202570534663360099738350687474233535416191749108766447652271064165546245356477690659733397828467248460703498301876317485526574316178299540197169430488119220029983231710217762591641400353352682821397648151055893845960355742084)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1889953982473165119289061923555161535899829924998774387982114512792342719610596464]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 113 s14 11264 (Replay.Compact.unpack 113 11264 3083454200947665293645967326195186309568055179752418633871259569405012099197390630038368048976495029652977536525814755586788716131576689420671607390698895698057011056261699767454618570474902402909839556273062468510953729709853405051259723418817355146035387287523155603812431956004558422267625478331910088720690268451845064533782030543622468408755917112867650067558013433687955339403815441583963107594080106447361744196881395361879395800977287779577058539173976242309075974382287157142194734350990558563191948851582759773139325864380104673924969083588647953757768117201852328002696518621301361936036906314234535804095921233888000)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490278496079358523999200169174085950191617792888082106941448 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11376
  rw [show get s15 11376 = 61514547676923695490278496079358523999200169174085950191617792888082106941448 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490278496079358523999200169174085950191617792888082106941448)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490278496079358523999200169174085950191617792888082106941448 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490278496079358523999200169174085950191617792888082106941448 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=168 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b56,b60,b61,b62,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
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
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j5.mpr trivial)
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
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b49 b56 b60 b61 b62 b65 b76 b77 b84 b86 b112 b113 b125 b127
