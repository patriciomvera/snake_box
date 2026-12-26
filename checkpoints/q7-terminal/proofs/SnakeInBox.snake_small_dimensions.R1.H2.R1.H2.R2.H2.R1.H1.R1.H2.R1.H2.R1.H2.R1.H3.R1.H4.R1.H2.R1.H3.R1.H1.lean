import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72022507954179) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4342021))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (leaf 4210951)))) (.fork (.fork (.fork (leaf 4260103) (leaf 4342023)) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (leaf 44535120011273))) (.fork (.fork (leaf 48933166587913) (leaf 57729259741193)) (.fork (leaf 14844279480323) (leaf 14844413698051))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 17043571204103)) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4292879))) (.fork (.fork (leaf 79716807745551) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4342033) (leaf 29138736029701)))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 683387633859443150674689409028) (leaf 31339638366229)) (.fork (leaf 48933971894293) (leaf 4243733))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (.fork (leaf 688339999733990172990170652690) (leaf 688339998553290462583100424198)) (.fork (leaf 31339772583959) (leaf 48934106112023)))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 18143619768341) (leaf 18143619768329))) (.fork (.fork (leaf 18143619751945) (leaf 48930482233353)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 27, 43, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 35737953378329) (leaf 4227353)) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 698225385127853240133640929290) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (leaf 51129505521691))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 34636696870935) (leaf 34636696870927))) (.fork (.fork (leaf 52231030431771) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 727958917284696616160911966214)) (.fork (leaf 31339772715047) (leaf 34638307647527))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 34637770711055)) (.fork (leaf 96210421866511) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 4210991) (leaf 4292911))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358453) (leaf 65424633258023)) (.fork (leaf 65424633258007) (leaf 65425170161703))) (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 100613300346919) (leaf 35737953558581)))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 35737953558569))) (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (leaf 66524279136281))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 59, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 31339638497305) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 70926620696633)) (.fork (leaf 67624193450011) (leaf 35738222026797))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 35738356244535) (leaf 35738356244527)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 34638576148527) (leaf 34638307647519))) (.fork (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254)) (.fork (leaf 4211007) (leaf 4292927)))) (.fork (.fork (.fork (leaf 4358463) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4292929))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (leaf 55531042054213)))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (leaf 4227397))) (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (leaf 4211015))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (leaf 4391241))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 4211023) (leaf 44535523123217)) (.fork (leaf 831958574674898568059919368208) (leaf 4342097)))) (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 68727329235029) (leaf 118205486719063)) (.fork (leaf 65426780905495) (leaf 846815668756404478286534066198))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 66528440164439) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526426767385) (leaf 67626206978075)) (.fork (leaf 52232909840411) (leaf 4366867))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124801482793059) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 65427989127267)))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 66527500755017))) (.fork (.fork (leaf 66527500754985) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 66527500509225) (leaf 68726792478765)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 4334095)) (.fork (leaf 65428794531939) (leaf 67627952005219))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528305913909)))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 70926889590901)) (.fork (leaf 66528440377399) (leaf 69827109511223))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 70927023808631))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926621139033) (leaf 70926621139001)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (.fork (leaf 4227449) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4325753))) (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 70926889558125)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (.fork (leaf 4268551) (leaf 4235779)) (.fork (leaf 70927023841401) (leaf 70927023808577))) (.fork (.fork (leaf 70926889590849) (leaf 70926620958785)) (.fork (leaf 74225961426947) (leaf 76424984682499))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 69, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 89619258433539) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4473219) (leaf 4571523)) (.fork (leaf 77524764762243) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (leaf 78624276406403))) (.fork (.fork (leaf 109411004637315) (leaf 110510650499207)) (.fork (leaf 110510650499205) (.fork (leaf 970605443289509502063450554376) (leaf 970605443289509502063450570760)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76, 84, 100, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 970605443289509498214958530568) (leaf 4424073)) (.fork (leaf 4473225) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998)) (.fork (leaf 4407695) (leaf 4571535))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114908697059465) (leaf 114909770817679)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 4424081)))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 1000319630567095617528907464724))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571541) (leaf 1005271995260933923337441165334)) (.fork (leaf 1005262323854377006304043515926) (leaf 4407703))) (.fork (.fork (leaf 4456855) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 123708011454623) (leaf 106113677893777))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 141302345244833) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413499013) (leaf 125905692565637)))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4571563) (leaf 97318390292525))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (.fork (leaf 4555181) (leaf 131403384971407)) (.fork (leaf 131404458745999) (leaf 131404458745903))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (leaf 134702322458677))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4571573)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107728439) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 106115691389111) (leaf 4407735)) (.fork (leaf 106115288719541) (leaf 136902151184567)))) (.fork (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 4473273)) (.fork (leaf 138001260109979) (leaf 106115557187757))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 106115691405495) (leaf 106115691405487))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 75, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551866551) (leaf 140200551833759)))) (.fork (.fork (.fork (leaf 140200551768223) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4489665)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747289221)))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 1124119076506712518494186946630)) (.fork (leaf 4456903) (leaf 4473287))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (leaf 4538827))) (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4506061))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587981) (leaf 131406606491851)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4407759)) (.fork (leaf 123709085573325) (leaf 132505178595533)))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (leaf 132506252353741))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 123709085524113) (leaf 132506252353681))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669796396540917596242)) (.fork (leaf 4473299) (leaf 121510330785989))) (.fork (.fork (leaf 121510330785941) (leaf 121510599237717)) (.fork (leaf 119311307415637) (leaf 1158785629363652716748094996564)))) (.fork (.fork (.fork (leaf 123709890961621) (leaf 4473301)) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 123710025179351)) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 136904298930391)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 1168690358493065901385463300184)) (.fork (leaf 4473305) (leaf 121510733439131))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 138003407790235) (leaf 123709890978005)))) (.fork (.fork (.fork (leaf 123709890977997) (leaf 123709890928845)) (.fork (leaf 123709890863261) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (leaf 140202699612375))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699579551)) (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 4588001))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008962797667) (leaf 129207986053219)) (.fork (leaf 133606032564323) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 134705812644067)))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 131407277777123)) (.fork (leaf 1208304440598833874761887842408) (leaf 1208304440598833875861399470184))) (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 1208304440598833875863278518376)) (.fork (leaf 4424169) (leaf 4456937))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4588009) (leaf 130307900334283))) (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 132507057873069) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 140203907735787)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 140203773485263)) (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 140203773255855)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358904047) (leaf 132507192074449)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 138005018599603))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134706483601589) (leaf 1238016210762704572061983342708)) (.fork (leaf 4473333) (leaf 140204444672215))) (.fork (.fork (leaf 140204444672183) (leaf 140204310323415)) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (.fork (leaf 136904835801273) (leaf 4497955)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791611)) (.fork (leaf 140204578791547) (leaf 140204578660475))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304359002337)) (.fork (leaf 141304358969569) (leaf 141304358969537))) (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141304358772929) (leaf 141303419248833))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1318945)))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (leaf 99515533533201))) (.fork (.fork (leaf 137998441078801) (leaf 138000856997941)) (.fork (leaf 138000991215671) (leaf 9663807499)))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 12885426187) (leaf 13690830859)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 0 19 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 0 26 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 14227767307)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 112159850332176)) (.fork (leaf 113259361976336) (leaf 116557896908816))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 10201751576) (leaf 11275493416))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176)))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 10200834072))) (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 19 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩,⟨(jointC h 11 0 25 0 (by decide)),⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 112160387203096)) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (.fork (leaf 117657945423896) (leaf 131951596797976)) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (leaf 12215148598))) (.fork (.fork (leaf 12885426211) (leaf 13690830883)) (.fork (leaf 13825064995) (leaf 16107462768))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩,⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩,⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (leaf 105564391079976))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 112161460944936) (leaf 113260972589096)))) (.fork (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 131952670539816) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (leaf 13087653934))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩,⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩,⟨(jointC h 19 0 37 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩,⟨(jointC h 19 0 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (.fork (leaf 131953073193006) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 112162266251316)))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 105565330604086))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (leaf 113261912113206))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 12885450816) (leaf 112163071557696))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 131954281152576) (leaf 13690830915)))) (.fork (.fork (.fork (leaf 13825065027) (leaf 14227767363)) (.fork (leaf 14362001475) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 131955086458956) (leaf 131955220676686)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 41 0 (by decide)),⟨(jointC h 37 0 55 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (leaf 2301963))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 3088395) (leaf 3285003))) (.fork (.fork (leaf 3285131) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3776523))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776651) (leaf 4071435)) (.fork (leaf 4071563) (leaf 18858770448))) (.fork (.fork (leaf 19932512272) (leaf 20737818640)) (.fork (leaf 21543125008) (leaf 22079995920)))) (.fork (.fork (.fork (leaf 22885302288) (leaf 25301221392)) (.fork (leaf 28925100048) (leaf 30133059600))) (.fork (.fork (leaf 30938365968) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 2302099) (leaf 2433171)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 41 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 3088531) (leaf 3530899))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (leaf 3858579)))) (.fork (.fork (.fork (leaf 4071571) (leaf 18321965080)) (.fork (leaf 19932577816) (leaf 20335231000))) (.fork (.fork (leaf 21543190552) (leaf 25301286936)) (.fork (leaf 26911899672) (leaf 28790947864))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩,⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩,⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133125144) (leaf 32280608792)) (.fork (leaf 33354350616) (leaf 2236451))) (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (leaf 2531363)))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 3088419))) (.fork (.fork (leaf 3285027) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 47 1 (by decide))⟩,⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 18322096168) (leaf 18858967080))) (.fork (.fork (leaf 19932708904) (leaf 20335362088)) (.fork (leaf 20738015272) (leaf 21543321640)))) (.fork (.fork (.fork (leaf 22080192552) (leaf 22482845736)) (.fork (leaf 25301418024) (leaf 26912030760))) (.fork (.fork (leaf 30133256232) (leaf 30938562600)) (.fork (leaf 31609651240) (leaf 32280739880))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩,⟨(endpointC h 19 0 25 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 38 0 (by decide))⟩,⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 37 1 (by decide))⟩,⟨(endpointC h 19 0 42 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354481704) (leaf 18322145326)) (.fork (leaf 18859016238) (leaf 19932758062))) (.fork (.fork (leaf 20738064430) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 25301467182)))) (.fork (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 20335460404) (leaf 21543419956))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080290868) (leaf 22482944052)) (.fork (leaf 25301516340) (leaf 28925394996))) (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 33354580020) (leaf 18322210870)))) (.fork (.fork (.fork (leaf 19932823606) (leaf 20335476790)) (.fork (leaf 20738129974) (leaf 21543436342))) (.fork (.fork (leaf 22080307254) (leaf 25301532726)) (.fork (leaf 30938677302) (leaf 33354596406))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 38 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩,⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩,⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322292800) (leaf 19932905536)) (.fork (leaf 20335558720) (leaf 21543518272))) (.fork (.fork (leaf 22080389184) (leaf 25301614656)) (.fork (leaf 26912227392) (leaf 30133452864)))) (.fork (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 32280936512) (leaf 33354678336))) (.fork (.fork (leaf 2236483) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2531395)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩,⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2793539))) (.fork (.fork (leaf 2809923) (leaf 3088451)) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3940419) (leaf 4071491))) (.fork (.fork (leaf 4071619) (leaf 18322391116)) (.fork (leaf 19933003852) (leaf 20335657036))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩,⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 25301712972)) (.fork (leaf 26912325708) (leaf 28925591628))) (.fork (.fork (leaf 30133551180) (leaf 32281034828)) (.fork (leaf 33354776652) (leaf 18322407502)))) (.fork (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 21543632974) (leaf 26912342094))) (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 32281051214) (.fork (leaf 33354793038) (leaf 18322456660)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 47 1 (by decide))⟩,⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 47 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933069396) (leaf 20335722580)) (.fork (leaf 22483206228) (leaf 26912391252))) (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 33354842196) (leaf 18322473046)))) (.fork (.fork (.fork (leaf 19933085782) (leaf 22080569430)) (.fork (leaf 26912407638) (leaf 30133633110))) (.fork (.fork (leaf 30938939478) (leaf 33354858582)) (.fork (leaf 18322686064) (leaf 18859556976))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 22 0 (by decide))⟩,⟨(endpointC h 41 0 38 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 20738605168) (leaf 21543911536))) (.fork (.fork (leaf 22080782448) (leaf 23020306544)) (.fork (leaf 25302007920) (leaf 26912620656)))) (.fork (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 29462757488) (leaf 30133846128))) (.fork (.fork (leaf 30939152496) (leaf 31610241136)) (.fork (leaf 32281329776) (.fork (leaf 33355071600) (leaf 34294595696)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩,⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 42 1 (by decide))⟩,⟨(endpointC h 55 0 47 1 (by decide)),⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022507954179) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4342021))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (leaf 4210951)))) (.fork (.fork (.fork (leaf 4260103) (leaf 4342023)) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (leaf 44535120011273))) (.fork (.fork (leaf 48933166587913) (leaf 57729259741193)) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 17043571204103)) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4292879))) (.fork (.fork (leaf 79716807745551) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4342033) (leaf 29138736029701)))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 683387633859443150674689409028) (leaf 31339638366229)) (.fork (leaf 48933971894293) (leaf 4243733))))) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (.fork (leaf 688339999733990172990170652690) (leaf 688339998553290462583100424198)) (.fork (leaf 31339772583959) (leaf 48934106112023)))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 18143619768341) (leaf 18143619768329))) (.fork (.fork (leaf 18143619751945) (leaf 48930482233353)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 35737953378329) (leaf 4227353)) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (.fork (leaf 4342041) (leaf 4374809)) (.fork (leaf 698225385127853240133640929290) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (leaf 51129505521691))))) (.fork (.fork (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 34636696870935) (leaf 34636696870927))) (.fork (.fork (leaf 52231030431771) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 727958917284696616160911966214)) (.fork (leaf 31339772715047) (leaf 34638307647527))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) (.fork (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637)))))) (.fork (.fork (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557)))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 34637770711055)) (.fork (leaf 96210421866511) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 4210991) (leaf 4292911))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358453) (leaf 65424633258023)) (.fork (leaf 65424633258007) (leaf 65425170161703))) (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 100613300346919) (leaf 35737953558581)))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 35737953558569))) (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (leaf 66524279136281))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 31339638497305) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 70926620696633)) (.fork (leaf 67624193450011) (leaf 35738222026797))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 35738356244535) (leaf 35738356244527))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 34638576148527) (leaf 34638307647519))) (.fork (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254)) (.fork (leaf 4211007) (leaf 4292927)))) (.fork (.fork (.fork (leaf 4358463) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4292929))))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (leaf 55531042054213)))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (leaf 4227397))) (.fork (.fork (leaf 4243781) (leaf 4342085)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (leaf 4211015))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (leaf 4391241))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 4211023) (leaf 44535523123217)) (.fork (leaf 831958574674898568059919368208) (leaf 4342097)))) (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 68727329235029) (leaf 118205486719063)) (.fork (leaf 65426780905495) (leaf 846815668756404478286534066198)))))) (.fork (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 66528440164439) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526426767385) (leaf 67626206978075)) (.fork (leaf 52232909840411) (leaf 4366867))))) (.fork (.fork (.fork (.fork (leaf 124801482793059) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 65427989127267)))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 66527500755017))) (.fork (.fork (leaf 66527500754985) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 66527500509225) (leaf 68726792478765)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 4334095)) (.fork (leaf 65428794531939) (leaf 67627952005219))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (leaf 66528305913909)))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 70926889590901)) (.fork (leaf 66528440377399) (leaf 69827109511223))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 70927023808631))))) (.fork (.fork (.fork (.fork (leaf 70926621139033) (leaf 70926621139001)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (.fork (leaf 4227449) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4325753))) (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 70926889558125)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))) (.fork (.fork (.fork (leaf 4268551) (leaf 4235779)) (.fork (leaf 70927023841401) (leaf 70927023808577))) (.fork (.fork (leaf 70926889590849) (leaf 70926620958785)) (.fork (leaf 74225961426947) (leaf 76424984682499))))) (.fork (.fork (.fork (.fork (leaf 89619258433539) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4473219) (leaf 4571523)) (.fork (leaf 77524764762243) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (leaf 78624276406403))) (.fork (.fork (leaf 109411004637315) (leaf 110510650499207)) (.fork (leaf 110510650499205) (.fork (leaf 970605443289509502063450554376) (leaf 970605443289509502063450570760))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 970605443289509498214958530568) (leaf 4424073)) (.fork (leaf 4473225) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998)) (.fork (leaf 4407695) (leaf 4571535))))) (.fork (.fork (.fork (.fork (leaf 114908697059465) (leaf 114909770817679)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 4424081)))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 1000319630567095617528907464724)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571541) (leaf 1005271995260933923337441165334)) (.fork (leaf 1005262323854377006304043515926) (leaf 4407703))) (.fork (.fork (leaf 4456855) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 123708011454623) (leaf 106113677893777))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 141302345244833) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413499013) (leaf 125905692565637)))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4571563) (leaf 97318390292525))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 130303739076653))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (.fork (leaf 4555181) (leaf 131403384971407)) (.fork (leaf 131404458745999) (leaf 131404458745903))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (leaf 134702322458677))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4571573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101717107728439) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 106115691389111) (leaf 4407735)) (.fork (leaf 106115288719541) (leaf 136902151184567)))) (.fork (.fork (.fork (leaf 1089462194798065810292098662456) (leaf 4473273)) (.fork (leaf 138001260109979) (leaf 106115557187757))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 106115691405495) (leaf 106115691405487))))) (.fork (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551866551) (leaf 140200551833759)))) (.fork (.fork (.fork (leaf 140200551768223) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4489665))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747289221)))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 1124119076506712518494186946630)) (.fork (leaf 4456903) (leaf 4473287))) (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (leaf 4538827))) (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (leaf 4506061)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587981) (leaf 131406606491851)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4407759)) (.fork (leaf 123709085573325) (leaf 132505178595533)))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (leaf 132506252353741))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 123709085524113) (leaf 132506252353681))))) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669796396540917596242)) (.fork (leaf 4473299) (leaf 121510330785989))) (.fork (.fork (leaf 121510330785941) (leaf 121510599237717)) (.fork (leaf 119311307415637) (leaf 1158785629363652716748094996564)))) (.fork (.fork (.fork (leaf 123709890961621) (leaf 4473301)) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 123710025179351)) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 136904298930391)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 1168690358493065901385463300184)) (.fork (leaf 4473305) (leaf 121510733439131))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 138003407790235) (leaf 123709890978005)))) (.fork (.fork (.fork (leaf 123709890977997) (leaf 123709890928845)) (.fork (leaf 123709890863261) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202833862815) (leaf 140202699612375))))) (.fork (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699579551)) (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (leaf 4588001)))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008962797667) (leaf 129207986053219)) (.fork (leaf 133606032564323) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 134705812644067)))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 131407277777123)) (.fork (leaf 1208304440598833874761887842408) (leaf 1208304440598833875861399470184))) (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 1208304440598833875863278518376)) (.fork (leaf 4424169) (leaf 4456937))))) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4588009) (leaf 130307900334283))) (.fork (.fork (leaf 131407411962059) (leaf 138004481728715)) (.fork (leaf 132507057873069) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 140203907735787)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 140203773485263)) (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 140203773255855))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358904047) (leaf 132507192074449)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 138005018599603))))) (.fork (.fork (.fork (.fork (leaf 134706483601589) (leaf 1238016210762704572061983342708)) (.fork (leaf 4473333) (leaf 140204444672215))) (.fork (.fork (leaf 140204444672183) (leaf 140204310323415)) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (.fork (leaf 136904835801273) (leaf 4497955)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791611)) (.fork (leaf 140204578791547) (leaf 140204578660475)))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304359002337)) (.fork (leaf 141304358969569) (leaf 141304358969537))) (.fork (.fork (leaf 141304358904033) (leaf 141304358904001)) (.fork (leaf 141304358772929) (leaf 141303419248833))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (leaf 1318945)))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (leaf 99515533533201))) (.fork (.fork (leaf 137998441078801) (leaf 138000856997941)) (.fork (leaf 138000991215671) (leaf 9663807499)))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 12885426187) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825064971) (leaf 14227767307)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 112159850332176)) (.fork (leaf 113259361976336) (leaf 116557896908816))))) (.fork (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 10201751576) (leaf 11275493416))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176)))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 10200834072))) (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 112160387203096)) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (.fork (leaf 117657945423896) (leaf 131951596797976)) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (leaf 12215148598))) (.fork (.fork (leaf 12885426211) (leaf 13690830883)) (.fork (leaf 13825064995) (leaf 16107462768))))) (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (leaf 105564391079976))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 112161460944936) (leaf 113260972589096)))) (.fork (.fork (.fork (leaf 116559507521576) (leaf 117659019165736)) (.fork (leaf 131952670539816) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (leaf 13087653934)))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (.fork (leaf 131953073193006) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 112162266251316)))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 131953475846196) (leaf 105565330604086))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (leaf 113261912113206))))) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 12885450816) (leaf 112163071557696))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 131954281152576) (leaf 13690830915)))) (.fork (.fork (.fork (leaf 13825065027) (leaf 14227767363)) (.fork (leaf 14362001475) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 113263388508236)) (.fork (leaf 116561923440716) (.fork (leaf 131955086458956) (leaf 131955220676686)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (leaf 2301963))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (.fork (leaf 2629771) (leaf 2695179)) (.fork (leaf 3088395) (leaf 3285003))) (.fork (.fork (leaf 3285131) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3776523))))) (.fork (.fork (.fork (.fork (leaf 3776651) (leaf 4071435)) (.fork (leaf 4071563) (leaf 18858770448))) (.fork (.fork (leaf 19932512272) (leaf 20737818640)) (.fork (leaf 21543125008) (leaf 22079995920)))) (.fork (.fork (.fork (leaf 22885302288) (leaf 25301221392)) (.fork (leaf 28925100048) (leaf 30133059600))) (.fork (.fork (leaf 30938365968) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 2302099) (leaf 2433171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 3088531) (leaf 3530899))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (leaf 3858579)))) (.fork (.fork (.fork (leaf 4071571) (leaf 18321965080)) (.fork (leaf 19932577816) (leaf 20335231000))) (.fork (.fork (leaf 21543190552) (leaf 25301286936)) (.fork (leaf 26911899672) (leaf 28790947864))))) (.fork (.fork (.fork (.fork (leaf 30133125144) (leaf 32280608792)) (.fork (leaf 33354350616) (leaf 2236451))) (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (leaf 2531363)))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (leaf 3088419))) (.fork (.fork (leaf 3285027) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 18322096168) (leaf 18858967080))) (.fork (.fork (leaf 19932708904) (leaf 20335362088)) (.fork (leaf 20738015272) (leaf 21543321640)))) (.fork (.fork (.fork (leaf 22080192552) (leaf 22482845736)) (.fork (leaf 25301418024) (leaf 26912030760))) (.fork (.fork (leaf 30133256232) (leaf 30938562600)) (.fork (leaf 31609651240) (leaf 32280739880))))) (.fork (.fork (.fork (.fork (leaf 33354481704) (leaf 18322145326)) (.fork (leaf 18859016238) (leaf 19932758062))) (.fork (.fork (leaf 20738064430) (leaf 21543370798)) (.fork (leaf 22080241710) (leaf 25301467182)))) (.fork (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 20335460404) (leaf 21543419956)))))) (.fork (.fork (.fork (.fork (.fork (leaf 22080290868) (leaf 22482944052)) (.fork (leaf 25301516340) (leaf 28925394996))) (.fork (.fork (leaf 30133354548) (leaf 30938660916)) (.fork (leaf 33354580020) (leaf 18322210870)))) (.fork (.fork (.fork (leaf 19932823606) (leaf 20335476790)) (.fork (leaf 20738129974) (leaf 21543436342))) (.fork (.fork (leaf 22080307254) (leaf 25301532726)) (.fork (leaf 30938677302) (leaf 33354596406))))) (.fork (.fork (.fork (.fork (leaf 18322292800) (leaf 19932905536)) (.fork (leaf 20335558720) (leaf 21543518272))) (.fork (.fork (leaf 22080389184) (leaf 25301614656)) (.fork (leaf 26912227392) (leaf 30133452864)))) (.fork (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 32280936512) (leaf 33354678336))) (.fork (.fork (leaf 2236483) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2531395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (leaf 2793539))) (.fork (.fork (leaf 2809923) (leaf 3088451)) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3940419) (leaf 4071491))) (.fork (.fork (leaf 4071619) (leaf 18322391116)) (.fork (leaf 19933003852) (leaf 20335657036))))) (.fork (.fork (.fork (.fork (leaf 21543616588) (leaf 25301712972)) (.fork (leaf 26912325708) (leaf 28925591628))) (.fork (.fork (leaf 30133551180) (leaf 32281034828)) (.fork (leaf 33354776652) (leaf 18322407502)))) (.fork (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 21543632974) (leaf 26912342094))) (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 32281051214) (.fork (leaf 33354793038) (leaf 18322456660))))))) (.fork (.fork (.fork (.fork (.fork (leaf 19933069396) (leaf 20335722580)) (.fork (leaf 22483206228) (leaf 26912391252))) (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 33354842196) (leaf 18322473046)))) (.fork (.fork (.fork (leaf 19933085782) (leaf 22080569430)) (.fork (leaf 26912407638) (leaf 30133633110))) (.fork (.fork (leaf 30938939478) (leaf 33354858582)) (.fork (leaf 18322686064) (leaf 18859556976))))) (.fork (.fork (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 20738605168) (leaf 21543911536))) (.fork (.fork (leaf 22080782448) (leaf 23020306544)) (.fork (leaf 25302007920) (leaf 26912620656)))) (.fork (.fork (.fork (leaf 28925886576) (leaf 29328539760)) (.fork (leaf 29462757488) (leaf 30133846128))) (.fork (.fork (leaf 30939152496) (leaf 31610241136)) (.fork (leaf 32281329776) (.fork (leaf 33355071600) (leaf 34294595696))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,249914984625692740376979467474434691079,249914984625695158228834904699001540617,312389269503788992339116074812773699594,186104251986542214890497141950568992800,186104251986539797038821883895200616482,43974660955555465882030788471492643,204715715923834479875035254791665913894,22717804197570936019325552790081576,2795589178279578608743152335584827031729545696354209435692,43567507215594198805125342282715182,227315350220309965244915488546307739696,42512821916204311943080085215842353,38944762048520955777485351886524468,180786690887057399296261342489443831862,180786690887057399296261375476134842424,4536095224758256227553485590585,4496476306026850073976747790394,2177945403340812686520137377560824216293436,204715716399240931661029344854877540415,43567269502090665129625028923592769,186104251986542214742670987781759832131,196739373710084838569004015051107209284,4753999269073820604872522731589,3169205089899514502266808700998,140940972103,145237708872,42269670743487100654289191162679371,139865002060,30506011848043778176203174583111761,2341300881777161219535163002824500014649499,39674790119581311752153971198857441,212692057483959033993285395959386706195,25962752021863400093065534578921752,25962752094399687139706233443356953,200727545010068634460472869235045372186,196739374185455023761037313553412002076,24016036828635119678110564402598175,25962722379003041012121119165550882,2341281604157990682274428079804731822117155,2177964678688214697677821434983189379027236,43162096766047774152942870219264294,186104251986539797038821883895201075495,43242750948432238402841872903016745,285804709538530755002259443106014761258,3149471794041146863022618120491,44837182032233079302155846552869678870254386402796367481837650588707000620,45278893798428479172347842353952250043855893920784007021437419847677284654,42628623201256081545066078662753813142502114866189192278768215308069409072,421583737267223008509076100174138384825212033671008041663222883905953378767153,289791500574972739693747890257252716850,297767842154862020708585894520412967221,8511559388047523943204906263689707503529499579415775438962607674433380271075602930350821752607031,2700651025758472944734267859712008238141754,32454242362093741088905258800255293,2911758290802637286683556647230,148459852095,319035409552038214493930241276427374912,37321971159045143031472553543995714,36348465030176330186136438178844996,297767761025218770251015761027040022855,149533593928,41657524977320113908159717963498964063937754141016,3961659608259324773984574607707,212692057483966287548203083734434746717,5446328875626877383599471299677381579403322298355972060170324175917406,329669314529129430118844100839923421536,44542568424457712653901311507501410,10527002642641606721080588510808866888495141223,38944613459447729001544549563109738,111667484381026326074902016743526928751,212692057454248473050364196373801210226,41945152189828673927506035142103411,160190229542621812932054165234733814134,291384330431801868715561335,17841908446492996245775707139115049466559205763,5473288822293292425534522777315369997788698944383090657942202077319556,40242826342711010456606833787801990,111667484549423649446197269157554426249,60628377673685871902695921951572295522494607065609560414632078483737973132,38944762048520955687408959950426510,305741587804222453912633502745214980496,38944613459448024221507322953863571,2911758290802529200292499755412,3941850149484205748954369036696,24502874109260193320881697697501594,148460835227,24502874146735860711267074377716124,5556157812406466560071081202078,1644360053834124834132871930343378427253151,11419370043260310985160700407975374540652679588,30506011845625926320801133582651814,196739374353872897248060642359234531752,329669314667782341886543331485206188458,59413670316655553809014222359895598170475765095788958686410269458018242987,170161873261493698349549149023181214125,3451292825472194665471296693428014400256194493283630959301495505031615,51428270719527079854153499071537414638696522888682666740945353,231612340848771147036066838749053388341870196981380002342469281942366227010020,3437789811859886343367765097359940836209429943710237250258047672783334,1531979876404266715033265247488525338147170965784912626560155815245367459813348686946628276735]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 36954623021529327267179760702849108752060114124554695574070371473684629486277795354516886034889117019100459293401141968495041584007089711091088063331878784974885011606817422727536422115232341738898979851166825015894486558689612166836629554841396822094806551364504636039581062279168951828080184236476938207572072143827931759530238196165151002224799237576968215125929593566890495603413462611567743657649161549885981422870406997281195914966196767753621556910544887046830054069120761710402602892040144913519357969807608456726413979623783567031683982941109878179246822251863029742911626180830428740567642189676863441214529077265600379118594477684057502546853079058784661158326399647418466818017487417307900890901022802027222557616747125979058977336093281357481733387738555334702836835128959343875666368899461996277912352131818824787401098837909403607184751042620381583756951954422786392895272242057771047372302177005251212484923904997106474617405406137233002315679555277948002698746802947801920471445087476725248418310734877187923685299933130857024460188240657188233323783603882230306219556110549717642264838988195662984820766439363675720312244058695257041357067910569321757510417505738662952018924049342502237256898603157134853535096233877460978174909182070259388818970261954253893249057585892346812538495262802982216802075038889544824061547038147699746771206100769031654790083588827184859467438502574112124950711534561923777953933585460489094823791636078873898048580099073696341889528084045452086121195592309411912880625889044463548506474655083698354183705657943372525637996714853105324108324387817850203901800379701405002043558993696881132583616298434996944482081998328352393113908094496265072781641177682905434571619341314981211947275772673565875196498259047213608127236282730528051388335016276700381994897032370718127189652889320876021935966360096244524740364770707756998344128433350779302421503159215802941073744634825029191875576665113224180073866144576802252776983158171420938892098559785057022401352467180902212112406915460667024647144856379376962303039415780493611208166395994611705038508922070733196630361398624085515674982594865950904288561107631475729509455512377807589555746750150530629752666105376753985258513669219505055379396513797251383550212626505871793672398553008788333520326929833422393067295710716628647584534596482159494634360914061656435015882553832791466592821491586236617757315884239478947554957918162071386848930016456775962684942156112240607391686734317123288367880261707255160970189289526492796250861926990835881980647185203685446382125310901698990280566690936173980428817436777843282872710645804800124006655032165642360052630248768835735669637932421559364998797168276816193566227502307519267601688669105188133598421916971457623334468079785702987428745979799831574640906140278285592152332395513296318239931795488512173668268871885058506169915342664218345742023690595488954096257539749295338573113502652087810299214096554481437357808732860873682724369836917463591816734337187649804265119603052384064594490301116393658087121434827000868783425210575720520464905411289416930369410009222588152161347327840443435069346557216317724646073127900746133712039402138592314788681142308022054906437971657124271175084403688641088759933785871638717810786218475677830025841871974)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1481004570367263352856031381048371540398648,24503042583951422942627205405413958,180786690877146625427060612515202601556,289791419692923541869961864077247124065,30506011845625926320801136804270708,60186665907496096953206915016470625021150289300672041980588472171083764352,42837340469862738669863241236419211,43486615319706200879726026239840909,60517949732142044015003783297859922242867942531336220535236273333826130576,138791064211,138790015637,138790277782,138791588503,138791850648,138792112793,41944676733798531495709248820712090,139867361947,139863954077,139865526942,42269195287456958222492404841288351,145239020192,145240330913,145236660898,145236923043,145237971620,145238626981,145238758054,59744954141296679737904273201200836264580865117171750935571275383091663527,59744954141301500870811090641284895392193418326453137241058070620760609448,146312434345,44218049870799285927118155486925482,140937826987,140938351276,140939399853,42593713841115384949275560861864622,142012093103,142013141680,42918232394773811676058716882440881,143085310642,143087145651,143086883508,143085048501,143086752440,43242988661935772078342186262139577,144159052474,144159576763,144160363196,147385979581,147386438334,147386569407,147387486912,147383947970,147385520835,147386372804,147387093701,148457951942,148461097671,148459918024,149531693769,149534315210,150607008459,150606615244,150605435597,150605370062,150605566671,61953512972269660149883395077129484409365219988266274633223283134707438288,61953512972274481282790212517213543536977773197547660938710078372376384209,42269848960903835281478738002481874,43243404621879115461828206064210643,42188739131948003989034980151104212,41945350216704183943947613135672021,43243424431337890851080237217977046,44542112777886345611356556604084951,45110416416619516040888584421905112,5473288822294077063251446112410849471466599902685103452372760081634009,37159692081219635016118158491751130,421583737267226300924408653884129046405541894368653911965500996670240994005723,32291636424574613711617968346075868,3169281252668908119266956415709,3169281252668872081673844429534,2733434475017242671953838478047,4437086614293784211702045217504,4437086614293820249297304687330,3723878398533908730527935632099,3723878398533872701730916668132,3723869935610413541557664486118,3763492480381300689683561190119,2674044787859293618926168249064,4753961791930654664802058638058,4753999269073784576075503768299,3307908780684068547398021354221,3307908778618033211142551573230,3307908780684086572792720855791,4674761433972263605541853205232,2733473164185317259833700913905,4357848779192263241168394654450,3248480404358026903089242706675,3248480404358026903088705835764,2753243933792595895187973280501,3327718239459457803828832244470,5051104882929962842485103203065,215350837716757361802056450171237143291,4753999269073820613670764811004,4575714142308998702820921643774,4575714142308998702819847901951,4753999269073820613668615754496,4952064843050818288247933375233,3882421773158037992859834127106,4833217762395335503453114077955,4833217762395335503445597885188,4833217761362263787724288037637,4833217762395335499047551374086,2753282622960706514065220506375,4437086614293820240499064181512,4437086614293820249295157203722,3169281252668908119269104423691,3307908780684086572791647113996,3248480404358026903089244672782,3248480403177309174984658391823,3248480404357900795702069695248,329669314667782337311174340452933964562,36348603640773628055414814773613331,25962722379003041012127721604518676,20771713044615929974310198855373589,4753981135186490356633856152342,4753981135186526394226968138519,30506011848043778176238358955201304,38944752142582789855216093905818393,25962752096817538851015082238055194,23933897005755848159244089678730011,4549711394572603867728902718383357571207631644,26611551472501989515868194491077406,35374939035030261663501614721930016,354244615838900883189965544579389297442,30506011845625926320801142173078308,196739374185475575647508677245140505382,36347989618887365047954577283879720,285803330275256584802972368094839116585,886073374391403111043590286459438851384822646024966957,47488005385650867809738783000436189590894863530493219662232857285398631220,36347989610424589072672802137445173,1611692281590009245659086540274877618983734,59303795131343256102683243438141650581883735514267013359347858575783465791,305740289611161948329642283204863234881,8511596054695097963954459095509899270926697918660242321563255064110672789563016757243312246002500,305740289611161949215212099532488086342,3479275619725248328983523385117586881175982920,163707363415856724000925370810305104239307542401869,212690516020761455292052988652118086478,26611719851690145441419647567270735,30506011840787713996916018015605584,1341079759840499971006083916684386130050996685400183633,25962752094399687247816819930993490,25962752094407951443202838046872403,2700651025758472939899007879572004011414356,3961659608259324773984574411605,496667669902846185377121224854183955379038774301311068229214703659063340077910,36348613544293942338457013966607192,36348613619248818930129712503493467,7405904491031576252068858053320437284054703612198285415260,41378641290188386404907991969534814,38944762048524497642419495325668192,41378651200962255605644569186603874,38944762048524497642430492320994148,37159860451945310204367207345001323,60959661498337243165083762064544563464476194287678887328895535739919831917,25962752021863400093087530986476401,751327671079381300143742187551609514912241527158018930,1481023850745019875295676635358312045745011,180786690887019922300633359198328099701,36348613619248819020208301852234614,36348613619248819020188510105637751,5268825141150053860269454463867,41378651200962255605622576806564732,341258444614200906683808091031364788934652587824747390,24016036887872780005138174390309760,168821191800840131848027118312841203506587338118019,5446328875626877383599471522684833564709553713713154786653939235722117,38944762048520955777467757552997256,196739374353872897543190533140078793609,3724022260706406842602706703242,36348613544294680244259755021210507,2901980534962489597410538748409165874566028,25962752021863252519134941309997966,36348613544294532688325962169226128,329669314529129426429441249515931177874,886073374391403111043590286479992213703827217709568915,24016036887872780095223363494253460,24016036850396079687169859078362007,180786690877146625427060645501893612442,180786690877146625427060665297129739163,40242836246231619401088478442165150,24016036887874255834744861137048479,3248480403915305045320213468065,329669314529122175530854708355058373539,3437806266904969141883485585531856275393632449943830960464273365636013,329669314667782341886561350289278374830,38944762012251852897356984680977327,341258444614200919313745958197302217302307576102359985,7405832655303098032860191580090586048660726147649689097138,329669314529127008725411999445253886899,200732819238771281090624943554426344375,13070008007877329390585916222886971994437736606207309878201,38944762012252443247225932884710330,3248480404358008888690196353980,181454388682749623236625799429826548672,397739251164516792961962947,2814859607507293618933214021940750292456388,26611551472501694385977413647635398,13630809339457348391521168549581769,11683460271360928952060639893885900,138253991962742876746046859520825103310,19148843016445345784024781799429073,86177518546,41378651200962255605622572242146259,34888101768912445249870633092191188,354245183993966258135752028319805182934,26449272401930184010181749831209943,34888101785837554388561591849423832,196739373700172854888413843121997648858,285803329829580036330057194135986017246,186104251956814728543199351196382139361,200727545634048443732645679314963469283,36348613619255902660002401454822372,41378651200962255659665772335010789,139265988697762864978449525680317487636521699806319602948554611540804153599066154949776360,196739374185451395950524763940745122793,30506011845625926572996116450415595,26611551471292030570492455897830381,31804799165710647363615147497198575,196739374353835420547598536856754721777,329669314667782341886561420658827858930,30506011845625926320801133582128116,904032306555553959089378854991524403604803207920096249,196739373700178900403081743590612308986,25962752021863695313034909334672379,17000242760957380978814639365273130815005090308387294178810194311451706875787469755389,23772953756371182871565570886906224305877652479]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 9220565923123982089375803709951553554164145539432260579033008339795912320456443678926056149272334014539511320532590296794321755540851282770216382424508261323929182725356876814093654330746965763245578354964965235212466715459093490227185358891600473669031442041268426656928455079499180370036341459390692058833350779237137105176970780026573741002941560587557364800390547339042406830493870220027673162494026887264714695283678417954855290218331976677400230947619769343524882751097021069646073609622104463301213609053359167533430358804662106251454913696481658164419017047415063738645484663487751093174351559809818385679145749007360651845443581540979673826228798947568459699513857509466102130182083693543349121731770618355319184416416873817350825060133741391733216853612299077590475953016700966104854479128886784659427494152599976348881490216979312767709916891767070679848987928825261551461023332467745129974984407586319607670897903282075179851136628293295579615905086473407256773915957573418356921568680319536442514525217261343976701612561021680580542036095423497168797798803271554183337716955798992840949293665617193276710688537979711981624686699046259985824548943251528395614940939696144302452334712094566626970305096062306853499265386956435915805590591779879367725721969249681557945809057338861924879556455239941087008231827362038420043492719640867953419361228353365278929522714442185075160983882405414760771905847889902761848723493441165931498450720788350882192160985058683327759701337103391197810086748633984085156980475219607739352453434461259352924437308103024337966631567146242720128388092137655608862811647489396122336260792248332001273434179141745197801553619314527112553973339963743362772974654887219220481842111899806818270417018065602771761156706939737350133853779031101740934269492484550395990934079038990841025371449832240698843496438280914244788053980051279724706367118549545228144519442312116777853428319701513165981731303667316346258335732649222753056377448581836109250367614480654422545503723829367623196222863023041391596112936790922811444454891113491408198682400332695467206646091353389912842557380638340870879727703683384248420857916283686382346152114369569585986420022550947893647565719540940420318009219542181577210340712205973796375566889105851246515097350912434501876856286047702743804136880855044242646405187693786425830052509283034575874234500349702241987396659576833773166174278648493229371339794330702183305301204534936084975412730033006732852389696051969553495527156798041275369186039595382041405413554539026596885035573742981899926553671874145365125531817388536662823488417397814537334253159942540078328534418629419688777360893773977570374417018011429152359679455627285765028821119241091515826605765606184897703986932804970051186922271958800088959139461074502172173470073116419903472403120784532447985402235835378395686332105280747927629041718283924103970334872033640735917454534160399031113908559708924033289760231315212052450951700271462380251503466711590676334227101285326363588251132197668610003313654799989129620598136453110408060689822987864296189393839310050893451824559406750639126748453581234436379919282575915026540705197211609475878587575376070743212451904397608762802735870721178796179726428533252261243565179676379222000470571151792934288202340165651439174709608311192167543425032845052135727245589994818997583030058360997932506438263228265121350629843309186088648655299338388497063209864175387843172606758729190231502255773613054423527415009985780181942965217148275575457869518426819167701299040780475690068331990319202537367216245250703218321724359724368614831048751521754727941302679229376489498895466375955656414835902948194354986452175897611894979822463102681868215577039333822549487133872040852791386769394618506400182080310344865260402927700795729936941006025007732106294574050760065075373058514640806064588624232068256595293338706410888567879883532206071675795728477419336543172437594636398108601015429893940)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [9780105296836469554054740260565413975950580984960275263816780806282474009501627927855161317238475326027305986,139265988697762864978449525680317487636521699806325047466425346556219567628813860260123654,196739780467530425495439910442933425162,28162508938485507210309513916676966608024637029939864999389111437626545163,196739374185465904240951760211743478796,139265988697762864978449525680317487636521699806319602948554611552895330472768894603990032,25962752021862366931282223063634962,196739374353872896067342901056752882709,1377018814961397298710094143134070100016189727008232470,27098388727737259745465289083917336,1611692281590009245660119557938603012363290,4437085412451604391172205089820,252563705030939839788697532302248219679,25962752089563983933305310782460960,329669314667782341887047811617607128099,139265988697762864978449525680317487636521699806325047466425336652699253309742864048165926,51462858553128210562061603257339971485051500777423573237976195880180945959,24989711416483701102559725712348202,196739374185455022285189681470086091820,329669314667782337606862684192157209645,354245183993957794326849152608494523439,180789044280397931634582743388680098865,41378651200962255605622568215614515,196739373700171646552944082047056745524,37321971167507476194809173950993462,348267877318712142683245419468543038520,495763044205707625977423185121265815272658030703073123390666586471898740593722,11280538133259982205459231384879482356524236259778277807163,3307908780684068547398826660925,30505942510100884899502292956058688,212686864563100137711684613937781183553,354245183993957793293813470082250150979,359053624936848659371365446,41468604950067456087115,455767690506018993347859534,2703702151933648721566110946383,40242836246227044608562604036068432,196739374185455022285189657278682403921,196739374185451395507730837582561973330,17000242760957380978814639365273130815005090308387294178810194311451869036163065025620,1611692281590009244450013146703256426386518,24016036887872484803189796556543063,139265988697762864978449525680317487636521699806325053448194884873103483751203867881215065,163706025371166080703984609698564168187927975171164,3723874771756449886640411513950,204715715834672573900997489475398571104,9220415131473279904743260844288931987710562971142018700396,816250613611354318488446597952844399556456466489254114783501227118,40242836246231324307233082828952687,22068687851210498055109441380160624,30506011845625926320768148233294961,30506001937269170889537466087019640,663041005971593501958083965218830216821324923952436257466843510370732207746631891576016028022073599300734,181246185890695916327689641719604732126376664405136,38944762012252443247195142530569386,80937622799266784906992671535501735451821889959249181438134735655799563649921539555298651305471481005,4418432661437199196774044735652530641890513109546017593687277290687487231462790360258733654817399604665144715012818965681,24016036908427175359814274518652129,196739374185475575499934724654927221987,22124778550444591446594293426587290517248578790,36348613544294975410161736666748137,26286993318060046896767398479762666,180786690877146625427060645504041391340,204715715923878001794837172006498735341,41378651200961074599653096927499502,28162508938491734708292105825204628841282542929736783737303229759255319818,2901971893439053865579837921443282954589451,1776496305433625158086657486179196374947871998308781705764093375793427391094755605044299994382,196739374185475575204822857070028821776,196739374353869270913323647443304453393,200732819238886146457214738907034752274,18056804426209699105169152326789807127546750773003005005095910511352656738480366757312407098791188,957917871879315610108922875606253559101967573994181909,329669314667782341886867665433489052950,3169277634155644630609611986199,3169272790188170816862733473049,1611688953327415915705866931619878406755613,329669314529127012267511116365095769375,2896650335486922270927977336381814061733152,119857585710319015125355296985217002404918193132833,5051103672675887553964964517164,7405832655303098032839588059269133716424428897701885908271,329669233399483760924209034749625668913,4753998062509238274873430644018,3248500955949368384789242484022,196739374353835420990374437826412975416,265862475835275876673440246468148991290,26611551471292030678585444024489275,3723874771756197643273661879616,354244615838900884223001227105633670465,38944752128075679929761952311547202,4753998060147964961446329062724,2285753310224167632642424492977437404288064755520913485141558763668389211948909332780944987469,5620277838513471104152997434859958932336874830,196739374353835422318540011133500953935,3383679019506195164679838232448158383390542095068301686511282872751449,904041075565377960455108869058823410747661837083612614,4753999269073820598275452966362,15482503037084928835466123218406046918565451399120433370858458331689966962093678761471]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1512486848548659150978505224389006429793979063538475020767019389284112205340074006244544258892886109381116236634458830680816814711267754582882939794837295911938212527061287495154355526783002315979485982932194273337620856254618907941875581441534188279143408967097699051621818866413990918102906610695321061124752314854169014206939771515455426212701504915259442743989969462674635634289256597899274371319727262328283624551786722796270182624098740114867640329667756877581241861557706383016025631307929299849396526718559240857769237259189293720649863978962310739508331889931947961368683460592591094853782203975504215630644815468641712346987330326133389536550462380115096994420033942087777229620521910189457161769471063332336189405737870016213667408741815229693427502705249265564583764392477457074939393941028381385316586667506245813299502422783677591330844253493927938298147372406026644216666204413841774306185009570596537913828637072449388717832102378176619151085409226938365214990954405831683665614527905600386066387124036586175793428505845691638585421306860922140384471488248161842755005082590597435108576504071179529148850824768189843702128996278365749381120327759971515557582027873904325837864058532460841125940274384333799075346544509668587178935469311594025933829140612077474812628815667034193096679039873356076679656639483539032987337860944141914375197822384626230746490625715009438904432059913858063713105996053352330193992493428714225959014461327855061738347218783766120445397257275026030777027247637631064011078172428608247985715332221040917903395628089859686031179343339552520919070134662782360847535176183441068958869944312890575190561465636187373887312705861553063510285968386851245695014816746111617808157854362820151944815122507717737429516688122145596828430019897681949749086308993437191723235036819833050382891406485865994348416349298586346844266575426960428081820442218467559949001877824069142614433906967581002881261935336318420302644748364354070568384792738853318172749367231845380937069228098503042988507942879457591382728897382185168752807433376949915859255882179105786913158115064695831691758450841629706194259667969226170189178720764007207441785245291300752919477140261731405893196340635371567998257538084802972832967150384225142729213721654919095118736405568730632438852491799120678551832666038229352106065613941287299207893616910731844187068045094916559399607018584322168428183459070744780084486634200462720270136390420433455924955547074696911516125220055120051644088805469651918107563738402551549851267925243425654175340327709546813490243114631401810330820879225765644920917757858817999826325632889566940182872818660162856678922576324995637460440774014193389689051181526460483218889803603339119350240362402731476123333910964179049812660166162325606848652206148409862109172696751202165764917219233365205013250699540452004226694802889162152946717070004144385440631021845756209969883549148189792389499342714122637692964707327631591987874261891729102468376169450417217285057101737937213674815560470388112917014204011609975085034012125879754146616407086988988480558674201118460743259144952730925844811662107803847819988630116881441974884219569239206324096769805822324652560060691051921660381671952294375209876568666146721)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [297767842768886324823232579614715319820,30505942510100884917547477791118861,1210126202607445916836585667779079716194135690198056670369241272188235355201502334234663163416,147720483716729237895091023898813441918229454369879958662913224269556289993429412737029665,186104251986504738041974677508349728290,18032285609952299547740603503273125234158868941635737141468899446967320555838551201320,60186665907496097124900294217131805130061077196616678863930591952946763312,1874199930892569945635876077239273089171164908636523390302315779138459329333156208861631321654,4536115777825355249546074101303,37159692092101738334143883918808632,1426203646406363384273394832953,21905774902143333542426947486848570,23853123972658047252902510973785659,23853123972658047144816119916893756,36835133924360283479665662222243389,4437086614293694133112160032318,3169277634155644652601455580735,196739780467530425347865957849767319104,5159836853209985630387390551618,139265988697762864978449525680317487636521699806325047466425346556219567592785063241160259,139265988697762864978449525680317487636521699806325047466425346556218091853259166477030980,139265988697762864978449525680317487636521699806259711256755219886371508215638893078353477,139265988697762864978449525680317487636521699806325047466425316845658624779687262681142854,25962752096817538851015081432749639,3723874771756197649870732564040,5278660957928441062175480714825,5149915193842761513585971795530,5120204632899912386988392814155,5437269626206829298261298419276,5278658539781617894542712936013,4753998063689829893392087127630,4753998063689829904389082453583,22068687852418981315028874801878608,196739374353835420990320394630884529747,196739374353835422318485967937972508244,13247584645229733836846057142770467518093039189,4437085410090421160731156125270,40242826342711010330503845198173783,22124778550444591377269651226605962137548789336,204715715923878000761675388690687989337,41657524977319446616675792362226858838780171884122,9880080908113621204466878849548551690896226801666159843522306598608345172109562933981021279983197,116933333969643018812124374463653944861820362954334,110356576607101801813367781867384436560106065499743,163706025371154781616953599482190788302644208735840,904041075565377960457624274086967294291218753441437281,41657524977319448158416254658033963592196535981667,279013817936219498615447124066745743573391268011384910317094193053192293464566316633953892,904032306555553959086863776766251526758219632680900197,48552154674371923908199,43829788191502278694504,55635704398676391728745,330041766593454182076880490,45516044799233774060102301738178155,3169281252668782003083959244396,126832664798284822614446923534613992650119732531279480550443562767248342802123762177578605,883690587417443010141411715751191153053456997543196120488156960367,15353445833871932994659952995367725214296003433064961939449737563057067081857600296426907291981424,312392677037759477418690172661992724081,40323965901572368797620515268138611,1210126202607445949403663121206009102739739752047923272702828008962790171753788405554786440832,37159692092102476203906832300873345,108524213413721982187621044777635611778373124200073,2901985851874472745537396598698544805811850,981873342138933371906910622617085846730924689570502283,36348613582981044467807019990554258,24096740695467087333124574486206100,388070205934956382462776983,30506011840789337598651277476894361,139265988697762864978449525680317487636521699806325047466425316845658624707607677605353116,7493747368080310910407089775625754896253589194,36348465030176330114072247071151871,196739374353835422318485967937972246272,230707273439838422877113883122278245600701526112430730253896930799159645148929,17000242760957380978814639365273130815005090308381312409361009110364131874371362985732,3416560508131001103052105197291204133565221315303827970736322604652023071780214545,2902234421972507958992662865102700430858006,68036222405069095048983,2814896167119304057994264879592596118247192,111665537269694703665118419022954895144,20563339767946091488671166684997229642455815988,230707273224073275066855597875101711360576328556063137238808029138469345400629,1889953982252147516004875009261168302360364615231582026787687654884278180983707446,39593719909542588390183142310385464,9345982295343705210089132149744933754621016185351493950217883149005632460141315719987180051994425,230707273224132521065257114403520076512133040029963200469171465226818976585530,1889953984019156360216146539873347716780433795704085731509528860598864971607152443,230707273224152269530352035264511349455266866747766897082863558859368412845884,230707273224152260290335648207339108189735226731297996413082978669686593525565,230707273224152268325148502070268642798795297491894945191211313522273786369854,230707273224152267521679479940773505027814251321313643930109816630877368719167,230707273224132514235647778766498854425769576012649068110703759150179288192832,230707273439858172145677826112764656314816399000815728128690521323105499060033,1889953984019156360209316930537710695558347432240068417377170392892788331918759746,228784171251524465757070864356082887141659812618017936260748779792390113838167781342811971,1874199930892569945637201293417696878870271765763125840248078412972549311173464856823431534404,1889953982252228412305948174706124635544544874823709331933909447995764336368916293,1889953983356588707632439832615069574554130006107907678914438918539211523007551302,230707273224073275066855585899557295071157816795069617961584966077758088255303,1874199930892569945637201293427569906214199002016055655343422516002445726367266336003523188552,246687868500345964360793255038239706457784652339592110256791395002435983103571173998434121,1629755613732468668748353099480144812438415656532920772042027051152902055608031208576028612426,1874199930892569945636428297836729363070006309359480628492747991797562643073088133290457667403,228784171251524465757070854481649472425696943197103624085847232618767992417128657520269132,18423927198007573415997558120116349147337161199693788803316104434770300091560454995278675667162957,246687868500345964360968576966804051676752095686116865723695285577975778503691514895505230,246687868500345964360887697127405324171501528545217067187869683192293087891416521516357455,246687868500345964360793307694988265150511435202967212448202863497568614483295118605522768,1039013190391792271645033432942712765571553511898010063335550312257127788990727958872119678801,69149497586994179975320632209829503335532847007765242906030255844265253470615358338875433845876043964323394066258,1874199930892569945637201279937723545294951868429618296738263076153977099903178616271626409811,246687868500345964360793307694787397894979061418524467186660218172253339109072269501110100,69149497586994180075453172662527501392144563267216635790676236203308015806885478267339401017042623093474475480917,1955681369945986442556053417765343106149797275433494358547185401314264855335724020657490597718,238730696717789376319392727078984201135934335059107166200748169830698656362444503493220183,27988463682609161305810543184574805166455503420588535842135762926767036661528424191987,1193853674575613011470995894299076796392647457524918532031692379178705203737286963783568908815497447970804,3416560508131001162291273989475087224559902866824847499519764731723270475638478837,3416560508131001106344119040554081791290950659874930330106745300181555121785772027,348295136550352509404691742079052191742,68036186310300840695807]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 755932309264728385023853877481930663361226456517200235888822198352503513584761390589655944527237843339832518846365453587704293417589679949209452779979672513836392325109121602375543883442286788386447203592978063511882329984332887191366485970039702793998898790761193212545260996446757070917644078205139035059671298289024971358800749138478405844698942191786622696878964505565958151595660438948529459516644830722919770992826089247025811467744245347176726689835595710707417143383482814377658943191034553668589053333436883033018631792174194473124631964946616679459695623294373004699906847898724879225267738397256580055921854351634806028982419856354491004770322298274263678213391466749774919504198399314126722858044060608922195072414990425966993842828610480245497252781893450464922092339149198028194562904729558774402042939339220938619711642627381046617127368102086323672135706540768069233234474644319666046192890681566156255034602602818943989701361760934101374718583070210515250563303803784296476721284113623311698019076934635610687029157454481539228294964535290952573816506175229225698500580666324730602200384656730813343005185432154314584845119302460564153454046762440300125746628704900198062445814076927793508056346594818674399204412744867488737848956132137490926685793479787586633830525287520675720484094818136700455628933034658680665001567912274023693635511610995645602034831310303589333122665893272900605158867991905272606534038222734354089732252065915884723250738808821100111675608020973710994187421919836419151580935190966772267973173444529636086764078620211420616672434858535542047493656698353755220083731320795045604767617694308183303843990650937688622950101056560703720306386434609924654395879681743711407551688187725293354921028113753660175729732206065784704353174650516641913539310844055668625657598537695645552686096074488426245648096861307610994306320145525213453658250722649546724783412328963901215756349502165608832174854208655733455058987752006399651791840561278338082823248103275060821889278199772402705264545635965368753591339657019585804401615515143256023689846369199283748759182895603745123798484092593941896978610189101693825383059057167477993143612638685131153459218235378946056488830927393414883566759410559052207850645635210357423208392103011017340475015005940104628411455200491172545759130756979104596926505477234681265879016832660896206283508535210042638507565527580419719520262572914073298874990458105706624342290959385711948497205274373568262115481689891821513227891542359369182195466366332164382951104961235650861817998920331323392134144494648811199061421690305323237225363056852504142248014040347144844231156480544202002037003606894026425854184380562960276992741893879471804681497644693145296590382390223284447317417241333032685661144545481446086783354494568888309788919075775282152766478237331375600488405453890987906161498366042604828568580896039432104460169485794520232150594700051003918105606680737657955173133699970468862420930855903799605075705506841638382193779830796744251217189242278831380138844970880164089244140097967678428679076515131297813612405041643301000731369162725746754221994965589309925591738196486603562013457560263525528113346697292189823197372692218657303108021442739419775289113038048966323536629842242608376819272882706846642420596920433350806704024951737026116972424379126824)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [27988463682609161036202846379007488248181439709858571742289788132296151820186765334739,24989711416489013764852949767592159,4437010450491282843585693620448,329669233399488596627505512079257245922,319052122287298452925612843631112820963,196739374185455022727983607828269144293,36348603698803543262541502466758886,1140866979412073389903458514373160858718385764813414788844956195599646336003440236223547939048,2700650360008570969491268022784478535915754,99752125782009489842670684273282452564096319592687,957917871879315626062822910633974637382914666137917680,194387434737612861030036070161658319362414793201906,15387089522047276938500618198313377805365530618775185872814575407291852465531725362433499542427900,191842652128767308475610779109054196392589065820424,7258716076169727321545649778172901950622073161659141167370,883743013771136959699151272264453783483364284415868284104408668427,1210126202607445916836585667779079716194135690197922816895394030626801368551911761941197068614,64284780483442625395964152784056235250158006090193306229414219,107068917050387563242925899095298320969759679980099353473816949,5120677323338031513768032311677,246687807762291260211183705156516851507992109598217754489866181310331656323212257056102785,2020867018754834140044392014867704415612940529150015614933355480586402222742270216780858366339,68035447280103611144587,1307903929471501248977471060822729867924606173094021561397119712446697140103170420946833086924,1379906006494563763700517563008486795371280308306549206,229281494487934247208573727410459804374365091392492261254545010132453210725059373169744344,329669233399488593970904145081876879833,1878274500411420114004827160564576537603829117904925428749843129777332320867501777978361223644,168454879406279508639664053456330420070396953991656,168451578895990126107607467224589919458260718557678,1878274002845275971273103473457861425079394446687935884657365055806891357671770677069981260274,229281555226003431885354929009849535746995469925060042337786624306308032087856450461866492,1032592326678756855624617613980067039778308813397899592314432820119434998332494683105035371560565559368191]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2676181696081756748008218803596942237085571303880228825276579832289867001875390633139907523060004186400214753053027246720684726706902956327012579288457452087541060063292355496955206115045292886634205131658557922171541763097600073198182792063216690530406877417460269887161194595808508529587391680497990344052927703250001801962255484631501978121998203406389728800690753064430388680423072639511608494464790082099008313545776917015426144037963050182082960700171139096910562661428479139593449382582798856286222162522102088766886058179881212237222515446669934930804440909075990241547685699268056424524803655283506523318951359323626835739860906402193611025544540354848181844734264122938992674311514085462275489513167886665379134165760757910995091436515336925686384066841465702328143738494986742145402580105095373700309588658935835890910735363574813573182800134962378397554194443101704591438008396138331983245802924116171285806276774866948027301968897582259231995522717725331343794319585346074292258237677624859710857101357310205600081006950914826329221535507795280669822308426082190601678030835569187361923448312465143514094020473593864048170581173264168853171909220717313893021764129173056952751918853565080186686527361217535012882048808353350615343965111365096718531953663818746917542861097386276056055860610385246005599964246165600984327483990466853958386115525609241937838161803738505752973014173025718995941625024970763125966216873253306883806011952448385877906492582200777273091189603485372097798397320406720848352186700876036056204215275953590893711183224898375217632231672286488862088056304484515480714758966073687069871251425971937424641838188548039372746308573826716757086042215710801382130104168150882910566253172093446261489202078318446221321867112028696513445818748095307161602916303079301098966749204328834699165329672938776719253170097208416429595418497989189693073808228037855189271111053046064049782693589017561438136945626156904745633940682198388448719185732318076124437740743694720836050725762223920583030151505064171440951762705321126495952633556186230915516442310051357459099042560410033536778276173841147425897503442774601960701222247807118890889501514271516211357470794274068433978090156395008351598882421938069667994803731728066030747744295991157646233309078993813395349824195938726187269652229727982755177553436129526704414743370566286338045431829244331973495206017672442845380443116569017674659043744927012806050545958640019356802409435837528998458177484574544493315420433712173128407950826508363020175029187437200483249421508398857890348946946357929980208578791434295693730368877452672277429875593588183557253963933092309245755957184922936764949060974987264454773996197105924739549722138577100288886231553503571470375889840084257428490561146097499858203170483074518912949199943319836528562663810016558127509665255519504125902944603516459729834076943413329210731884847143763903283106693397)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2700651024622628262516547352407702521682486,108521135589658030588509201020270451244575123151471,13070693440453224485407330405444037269443691081322505280154,25962742186043669650285107191519899,297766625527204496146905902017716165303,297766625527204497327623638917856631485,627203996471386243083202702478621549560695918005576822607142057455005639099734534370479154612442526489332,147926181221425945361271171266323445586030607670861521519529955280495061382536547941934320207551535958,329669314667782341738987399898625219511,284706037646679130557169941247393951603822378652652605578267433916,126832664761181593128928863909088529563464360490488488717706299705055337266742539208203197,487104103122063155363568342797475478976062444552686967095520500673,99755203720420942364847687394837394323079843388356,11062487347334487942603347811156493484757687237,139265988697762864978449525680317487636521699806325047466425346568310744466487802626939847,4922357907851473458932661787593,1043089252548136675906795479976856930503947555063567406316472128447179512041375910576137542602,187506342629512169267521603750559109126265946433667776058150352326948396502542227366583247,59744954184086025113177132423090740616532475978589437313593491368734792657,2204199759058712230165072681807164352463022472419254785562576569694304907231291375840077978579,1039013189723947949707161341158222210131985413687132344233525767867647715001064869989097511892,8511596055689440746523129040644692240939194951799759219753544634169550499761256999684988978961365,8511596055689440835456881329086529522902191328394354696745514887912705583504031092012643470384086,8511596055689440835456881991654178814796314922130917475339958323219166911861140387614968955116503,8511596055689440783582026013336523265036513638238734757075005193012194222184142752069886876425176,8511596055689440835456878789176452645144626190759965187053160040381468376208646134617426240838617,1039013189723947949706498679149116980981152395789800945221383103676313878999765583800976907226,8403950132529746254323440351421249592752767904305912407609642357019771241285763304135333428453347063228373979,8511596055689440835455976703389362990125444680073974322465411216157505266597472829637581649058780,8403950132529846386863893049419306204469027355698797053590001399782107511405691768102504595032476214309788637,1210126202607445916836585667779079716194135690197922816895394030626801368551911761941197069278,18557426387753298118223534550798750674960494638497127974690349505001859644327238554847241641761760,1611692281590009244450013146703256426683361,1486468370563103889895195782924636499581923,19106298760414691447588567622277712189944490826501510322118716706980469738,1955681867512130570808686184019750759651207673148417802947052886024541042437479786232680651755,1121682348206450054021066522562751887875053,38944762012252443229207136328719342,1486422505706690099261426303436771876248559,6699966395649529292536257631133040707234843449794102631941729087298545,1039013190391777445734482274069391192034262112381441631752853636194077376826708726837757975539,568926291216413126335511251109173496490177410031465800566690811903010341170552584537637047544656399754146730989427700,137758661865838859172187856236729731843870173535225,319038817026562188917356532423262411770,22799092311653384577741966363106301,9345982295343705499110711781783017545539861100915502461490930204780984661403754289424313182428159]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 46106713711507864618674323958693726143235135432781762672666796570398771116532645378008599575769871498138620251770379222856786864715602271793934092473590459654261739718106642624829862550634710843595038000560659604898735258962452834370876295806027729397870567736921288856024610787855746208805160060868102982337741289627585407867330453024786327764500204731064443337985923010822298850125316560007918537691049552460582768627545786100305004598073648661094859291876176971937401930780147535769754225075539282179022343756471153340373410617103683318002299088420672268900587655177546263101787919551383744958914898405115832650077490945911715183450342131468424122820634236124929662444739673723560307241813724148403310876357567945303252789958767548694806717604115576817237175486496827828236555329129937979953270531016953815427122246315246378243696493389991848445969399797647323314636229269360845896093127584241743679421071418564912774690888937378934762589663175003709190899472545573590426850142103903145056680497535144588915258282004569125260041465271959685000490687312937737297743992955789114538863621795684102969028643309297167853025986270409854396366496190606679095643338894268096983000185960319275823297390547507437090434005254253759209439857830915041475967970421898417022791324149623996533796989421838693517057656614694893089698882385722949595177552044995007786512376767410299896067585357567328056646854342076695056484346049643763484328392107774383145540961554369205851554105907009633748065914870342660767528756315532153802746956465461776599972769295906068369735246355114188676904625693024246633950982758293720747975665533120217981077948448753581347303409710576219065445103367706474545583948521982889163310843378870723357074218503653715697474225313044710429870480163009830738648898248487337586375073010772376565385132711433216689506361592133397669872783159109136643284550158040810553130224113528805796143212700577981075392674797357538199594078452291306296621404489307325874044445956070048819699578328091805618371290532293250363390062996511373415959394489694602839788634337580343109754422274071178308230577106426185928992057728680230227952236612816258642039410543938725125212378779000779464908608006044457806455356707932010257835668907337041299473844333278534668336698041381894226161251966672691111322804930545234440745963142452048898555758182655609458534591524969512173919686864876281792319874358285455412999824140173544996523457259344120088264167166434899186312381077056350035291405590040679602526058721063764166347417571046365572785645694681214055488118796754798059978712635330344277656304812362634501249897679352147198922279647546365122532525926758404746336052873475390769994873747693931620711446899109981883668114007595479600945963569411588807386500690442306367351839543058992062997976609913669554511507348474716465066640956841444747227310888215276584376823999353713860355633122241786088606338751600786673632867251612814989204692820313716609962326634449900060760944176934747732771972194971946333617914616)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [126832664761216874083473790432988788211525342425121212478414374850263807794403927107148803,43833175063367327980548,238730696717789376319325337092173277775373141219396233440228392250735131949470367581576204,16815703892950562350283254057313397214787247118,1481023850745009956058883831352976476478479,136925088326930760595301629074065333266,279013878866958573292492771361535648863751598448494301522761154036070027260241605788343316,1611688954706926798435662228205162447019035,246687868500345964360793307698403008494561789538493881894427834027928295845083553380539420,19472896056278242406129368826420261,120974352615259122691546873347147602987,3248592836820578420225388846297,1039013189723947949705725467870472966497290750310809958066402799917392006072469533089805212890,766340950351282204969978311206607451845228256108780802,4463144892267073285137925789926160090047296138579181575429,201392078452777630903065320153860840712,5051644133874994990240136027133720056542716850098651012364,842228241557740824472391900797992100755754122049801428899410111546836521631683197747855843979915000126746,40288013329350044785948,1140866979412073389903458514373160858718385764813414848736648238370301611674761325191364713788,204720584246881338859006714030102191421,13069553010992042246355860416995210182237063697913593568631,2941563158437869562961677032826,30506011845625926320794537317670271,49585583561610315218073171793818959150524443571554628304394255711302229376,69726994851541250110655744868849504388108167111312280420607174913183945299057759215363547473981316500,30506011848044368562052540487343509,15543241091788084633985278109916208210348857450705608047845840005895163990483176365464,980124882026183578412880335027730003828121,140912772552032865212322556941645159835,5860834707449716548893453593000781330354824988238983765413,4842033775795345597370333668624531009801366019848331797223353505356427671292386914321492368092314252074251460425577242030,4697656369089957528873425740351470313404652901223271772032328432291489204691008230639297488836319937659248056,38483200975584932076531098193735822225280413736541719276816846564051483005969581904158614543958722722763078999487,573444380992422383084789866138830702919265604089572375915688338410857422341411678008364767096466242117071,1075147476780135135625209032139491798521070775526325261679009474311806275264064892323581704080205163896283,591098938123759823873652313910069873485262021917504051408477106257506408056292212868913964718512906209972687753813471,2490030020998104337380663707233444009620250694216778780597988625393188134540253124596454004684499833994520057889564677387308408872421,39665940691315471133646574689394299154232629741262577258303248239614195053509336396140145156076467382798657730047958369541630,2700651024622608485705263301509106892283391]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 151340258782535349433027076768824786835003705532411218812955196628105185721099867614933129186772970790370747400608062660995669022685900971020053499644886336519224089885832219496786108914594673905238228204913862078464725646176019752320853639016978419349917466989106917544026405176271982971079366224364129302665133337416682417377929103970241712912814502700488939589999598546891895735154452861403621039872661324629765295569640021781874773726228211100970902877842483380099695891718047429557909852953419552149355991666788421833537786801989910335787618689170271506698120176152644912900769174466241974190669810103777910232984697091338684387236291576384803425020404043003324733513448090772845221653978782737123826196384943534121831065618850423039971903285689761900017433813438769725296700432107256896271598566641994411848012869393264467333378982082724137755665003002874255760204966592267249137691705110215573387175604453407284525645443994548442731123491399103542819370775400511771259046065106999397476104520341816932230125204604693130588432257409827877087636521901462076993528640854713814328899750131493669827256833755530172352286739013444673466449736279660870665224030999308813209640182998818871116946915893065399208119049556354639771232816277184951164442431337295413085015348602884108486248354874505714343221790864330110958243107940640758518585477899297047786428875436312140817245303020711094734326604599961671137983963524121234263920434357014501641711647721040848684784834991616741779710935875999762487579741990396214774682090074305642559958078125567628204199575733091814889543539475103085539128604169459893252144300682205760748383688339644104021532495056305049272429975012180692419286824295187663289522772001218725941133084455790118486194361825505371184395264735158143764266246910586193902253762928677510464621561140828676062542368091735175210699110789405071506504926130576577466057058942389484801094315812243882451127708350795127778281768808081713333373343009803315362854481732484929970030830137291251921416175321898914209292743583765396040233337665245921658322614495319433143258145881542398988224620209046388369602818348584936027892191774109596147262641417076403873296190959007504578978599910377172515189961958435073310105144765023056781304472252503517974087607910303278334488913532953656299333008483746002283366587262686824786399523475280773887272059238914133172206041771203088150921583988467665616889882205179790626767283232645704217642731844380347182734310430271531140287300398080136959934298460998022656998009572875758613185878911404441427672170543706028098686579054576653686017505003287946974685987315438880788603410494149662587222148602154048458572041957509304197400614537196376712816136611027876830258361080775192732447341732318337769690278222470168437586310030262209791083919822955844558303916329979932061767297929752168809128827209945246563883078585640317127365939373169987618888478202059091675098012378957726640507606814230581496714135480049398308471880148290490165853923331765)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [38944762012252443265240331392655052,1039013189723896074849747150214923206696012846631139870363792377400017463656778861309925105451,290166991311534606006918994,8511596051213531507648406355979845738004104538786831505845251481646215525133192207120388375813971,246687868500345964360887697130820067515551882880743736634094653722652769253204956291374932,15543241091788857872215638657416159055008568260732958634785022892054494523128734130006,17201266187924727652883608269266777,127330231023934323689190513528062460977172489314575309051318739707252090185927632185565019,119644637841643717997961270835425091424,147720483716729242201848170496289503961521454001436538258356236203229914714335710132936546,127330231023927989321459118569764249140307171653201733159248117044850428405918279904894821,3451292825472194722347460099455323456761636967803063883577844612767591,1897368297337412622386867717240096440256048461060914605740317593051217998408425323,15482503022607383568753374160790415372255065190298189858519843575766229738467295862641,38483200975580557141086938863234341163608897358863121492729455280585908415515659415176811159802679452489801113519,69726994843386639789039347711902257040269790184996975172009672443807642442262183322544516162258051016,1003475371490507827580998405312689038065782146155529717974796002266226355143191910535322918823973336752112,37021716816154476444239725434272846894997579087195842505680374503830651411532425970482325680877793690122660535509463200800767]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 23392757802842729475976650658698543012895396519367585534792018318477109835976200974182136208140499196161698127950987305622881758950626103023449929247701271565566389744911631603049271721095732713986919431955448009105322843511389498351879067765521046353625684932630172958413262079315747436199338962162926305310088032209432945570467857823147770426177768196290764311219761224434486887065867950652149839299337459095205359936433570244703820601985101408837065537397804281028458919038551520743040303047840313996180407055494302964209426609865052424158139794911676324639253064782488342644605024972411877863310268682320645619412230354256316105666930634940295958903447620612195555094484243633034614757555989699365802609216157260487996798634847028987404709407868471161136597846540313134933459484221248127115166618302250474422104616988072218137241783502586778258547624056533546919109270594885849858198731647591887243024420330952485544868744282947640615983579482772448626918794915503834770032994819795778075376977646622140656622994086117802297252090922879222381690369912465678077086041273555300374884654849934439839116460120941192757676745444267791118915777946558630408283388539421921976199494660793204884434060080226571669135738126705401398373242707507867726857607573183188946360385258998525509935246025412945785938717611695847107689649649110048170209294492375563680014427463163338712190433190880056181364231619854375044209895546881678536600133086827069571388970286283592662222615623739475626040583279088851994013477391129665656644427261640499017314622071210432126070016799384151255606789495125570714695844494684455958430549109141025846877346443738467613690882037795368145009865967728036695401754474119752688148676171234673838228404157144376396782800133817397328678007707300530391800547889032254875327763557626582549322527876464642329514573754245337376082589934023578147008202964925332569626709070709235465100648749543573481037965414252766119929361498933679005878536973590487208761710686446907265649662738655139417727069345328623978502858093551520941865576915935920547157242554099873664696418054166411846884267149152884965910038441691145683382338387063943664325448047364490976273259725889038136505950553020966649063274460456587037505308916858565833150822437694142037930344198772313309490386407238006379611786344835761707474122869316089057949618211188329471728246932197295360298284392842208492584081837975530431841972105373616733910004878843989905346871356639076853344312799572702519016671626781153573219317924456236313383313862316440579155462323537930884155611520403134177784741356067019819959171853679907080758920702536054069725398058831035985314973731055341269849040886595670540469755115454664519480586025201156867830120038394601867007059629436848592952825869990618408840778368118367354436666164897637860564582724411800964117)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [45600675622578395652200,102811064643278909237352526952879895111786391851782399526839046896208104565993632098109920693872337001,43893669991815062738214028346073194,297767842768886324675622598228019945603,36348603679460730148707435671462082,159524722435279258383278575875751977205,4753999269073784573876480516347,29141923337370838643694400138792064143135416102410082688201645221983808675887450267901,30113265197796138227635895390410120417209148528099558096893984358543609291686847553791,3248480404210434936088977514753,1039013189845401795367237104001446012939954167332376892803375425005641543299888192701748846858,886073374391403111043590276555918537101780446831976716,22068687843956943137421666868928782,350923493178663382704348382329758359824,47371563053654512607508,1747801901475302159641019831213618345648409,41378651200961074779814674208366875,30505942510100884899528681235128610,1388512248159744227534116128950694748561700,7405904491031576252068854159018564011198678292726416679207,298432375498543073614266046162669150504,25962722379003040868005932969009451,290166991149275260942197038,1889953983025304827032306952966208608151627374415534468001348813950527246633640241,19473212983437327904354151263150386,16815676627818772847297947292145712084952391989,24345959509686692724791476845235768605322937174614817917747728610703685573330956558649,36348613619248819002176310619414843,3179084428597937832759425868092,30113257783482819755608581881048196535356794302305090367090081994227109006038179881277,25800472974261923173968176783139134,28337225582264580809025,15578613939272752863787444742398278,4922357907851473454532463894855,25111423198109535113332885581654124277511383157483258131882323,45516044848801503605796160755835220,111663590108855151976064366860700852565,246687868500345964360887697126802599757368094640855806831674374144708156786248204064760151,30113257783482819849998010280639459341661896664230027613630198774088050170688864100696,30113257783482819849998014298107217525450136552159830033909776718700517127441090715993,36348613582981044467807019185250651,36348465030176330096057848561672540,23728934904493757449955574970851504568756609373,159656241390564117306820197854337142080640401989016303881484339898278164085121546270646622,34059303947292419264580947762053923776048738770921009397883360553008358069747579363679,4549891071638355204385110300131858758770991457,413046755310814839438456815484394333870361783832884797891529515363,28162508938485507210309513916676966608024637029939866180196913733244658020,2060145019929749903983484871013,8511596051213531500237712644872494009017942202524086253421870262793528474113305774278598742614527]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 194309924938227365934766136326675073543218991408965926819520083525959179081881641884739329486110367302569604890829270672105303499377201062517457046536928895631627889197030918797517225329310318384551703984555581133620820489002351852928503900435562683528778118111543012742136142417551177959883012010242697738993756894729700596864719210047762085144233914830124149447693103941722944278314545457266408932045570022535408041589634113274991052214893834506707576123953470860927406769030734574642347910703320747875884677220543541962450461772395962229805695506048445506646212822752804139877271386165673346574180816899640236950875377716855588655528657048117811778463658252704274450389477429635487029600000110217176327631141506753521196231942250357847255218210733292389811273251057300882657128957768852118623356327144893593294921819571087951370539319362725878935524245204180076131478352003942465148403381342991434987971624345795217601414411030494470081178328501446535469299995132838271443851325799750772631561155206429981096754519548131228357415779204656428309105258954163119491657586757870444905362827727125513545951317408707291130815454729205968081768744564687898892302569910650336756703933419012369683545135239332477286592679233531786637739702868360661824648321548548658089796308023650525951605486149237606979209323725218731577916178600836079492612777483837992881060542788902103418793433406160703995492742890695933598225864281682057819207432064162158693258772028159404555948777653308318839720420626063379446011647729847826183949519992597876153914343006090421845381856833402211872802104487473834417971382232514166223771234734277969471972797528603303850569496429349844627729903347981574738533242481721307397752382482060123922201031747855267315474180325660307175128690335730766051280495841095145029281073422793238079133444102711564287608582192139837452082391094594011594975279684232722222480818796515999400914800071920958582742051851918706301004795397049281699864622267458689111254053253145279625167646258083073784517966233396448140678545316912559340021660565551815257718250436958692192271883664909716646080624981380627340336002132185094094946443480587807323262140351872808777313687927009574952255526133379233885501574645767725554470201066952242178950898782724540592096717004374653146462620449222915710310132184596604839027280299702109285694790534208083286499929904690486572317362319702453489291041327128843595812221402783416622705092050702511190848343383160064356419118899713167990157046361885311961560168961107316372472155725588136540050352129084238069598159964046368705957751261750095883392809658998444872209079508044261178627371791191625058831787811425896020164409126844472719763650856998843387093205296696031126124673444497531121691730435305374295990789041660782571768825270974426765823779692660361350296931728057442670512163363214969858898841821809412489885091129919300610406126931045343983142753264464803886047654928340181131505306953155787596965428989091122607638876566377085574962302572988250272248159479648797253847360715191399802539009322162971066970591740655076577262199313223646703463821073950397911253491230048259796)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1039013189845401777274170926603233897876753697921356324125036874551524302318224005664782524928,2535573241235889011043306938886,2700650360008570969486398046258649544172041,30505942510100884899464909291299340,36348465030176330186134239155102228,36348613582981044413735236354482711,12583504685602265731052838786681420186041428359762395815446551490002721352752278556878429734674970,32291636445128713828308099138691612,27259962848026280277085054622460174131319101507302000112071177241896501458545940734494,40326184291328594587365605987000863,6699966395648940775335718080614753945297263825011337405134748249399840,3228691499240032483407235752486,30506011845625926320794541882090023,145734091134718385189330553503305272997149347842397281742149948630213037565586787571236423669081285160,139265988697762864978449525680317487636521699806325047466425346568310744250315020513157674,3169277634155644667994081370669,139265988697762864978449525680317487636521699806325047466425316845659953125404554058375726,285804709479109633116561196507926569519,117293223368391777464451261618160840777972842603064,126832664879799734038327931868186788197032901701584097644140020462426418495591086530077284,364510647879031653877258571959920289871894991841971300524125271218192853930265063197531465946663494923130294191104615,1039013189845401778179348857847196884895489342710382488034609226640732255363924053448374461036,289508385602228974066137772035636446599782986301131349964823940701360058638958,8511596055689440835456881329086529522902191343360131463013960770318438270518769213289392710460030,196739374185455022580409655241545622144,1611692281590177662325123501533747587851078,196739374353869270913323656240739656519,126832664872390854879344830458590368151552295022424917018627943952206428567273937785955145,30506011840787713978870835596469066,126832664872390854879075222761784727203010138576290573451501115624568172457543986187445089,249905248999732953062303674019574162274,230704401760628233453369420319298625009835759104072266298715592503040805348196,15320071036435000952517292203338718730805106190644277746986809598403637052535461696026558884586341,4437086614293820216304707609448,27586176753566502289896292148355947,196739374185451395802950811351068713837,1629755613732350068701283129604658871253986511229468828491486410168571763008758746381551772526,42188194438332046875535299961922415,26611551472499923282298785941791601,51462858553128210562070582723399732552580944217035782080848961929724994418,2940209146320842284436787560927086423483252,24503042583965442486148619364934517,204715715834672573900997509266607874934,3723877190198438901274415637367,9780105296836469554054740260565413975950580984960275263849706611606757465248368124832497405944080110773707641,43832490604193489658746,9927157989112095377555392085712782382119206877899203687968226131150983459016179736342096478324407813957329795,3675934788022805145941884975310810516468749755859756554538076080954416677385249691,3675972782743932706246440170135064202449678837183714127789168970366976342255313820,16555109654589660599346687736651460578830551812157809469843302323613962430504151131686916826702799,74557585671487696219861180281480559783883129273135180187584667585942640029027428275080595471761931093966342693887]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 6583140567221813987628163681723814245687951250844703151438929315636912954384842838169712286277949069529836064406562900073549967404108853704456714458812033979059007200627561630217809645001207615775974380404751840607556303472041115628603441659408553433431301993883061386870734736572161965053350217836489747393037753509654538663528826413757732811606074086202570734054426465329937347447515059277259934143194075818148437548703559461503684440452960444131982882030567386675604244397889597103370463942816357104714893904872425564873993498563426727477753147189212948460619879535716570531508690490096349569779311502858867533489100999401920682655635706664553372391685877297097946005609005037888768516756791635426245187350127548017557743631383828926765615722249663560570504937472820109421797623266152394080982248635287590425697444582688115485710294570574192455787262737377199829943083600983766551673623621020922176369603924442217595093369373174905068664235958369725067783944390359117263119461093514458832487645406064004188482649264174817482540457853162449825769809311067374463479445160251542148522935821516327878866386511766966393872126694742575319771671295944738963674124451703128783008002526743105099581164327456346927570302215276942515581426283264419446588962322932523482520691206555973642217405333514043169091411896304102648851188085016360457726284682245151775753879094726206593029054911859158152427451047572627539196141482101128678396365671682830133345725240591724189085566289783773986721840745335634497560622814110712988469725121363406002774626198062711489572306800146436047965239487120205999000997049845626888679729677423779916246055243257052445023655715561048176814822620142968684008184613655795472659739181631765936446805536985311592693577093515389606018122623041045682406471983302064402129993208889382367886126540173224698138783438351326841960208664500497010397704303757306463584072038572110096129559231266247029310910474996438339282892978871003182938880604029618314187759242812362966082563493338011179175890193386887559296027579037784655310017255399366246700545546556870515405737684899680912449406024527012564984165953960002293528633676458640656710008056886332659820448276015827011377038870888702826099782634856462564771179855400592669328125748917948470238446712096108419216293597894872599391052858374504776407223628310418961320792750116406106171435149618864798260066888454753256340555818719963579744443000581411696680509816243846989144767787834194434041258071468166372179310952203528126780944343430236707103959677154992702318354583116547658896104537056553660446632987377663341091014048153866543122111804795148869461050332539411885286743265106698356734275626673853500322397270580451715426612257198878971022950768876757363474543841034835167643930188998359848930435607793508142971347264913744985350180116956185296136276945349520718600473437768049302371450126250609461106134129958458356470705220278987667934721460287266752072947483232385866292404271554341714217334576973265619533603046711268081384343313125770280)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [30505982130226771093715440998556679,246687807762291259437756753523794739757378738626829407167213277133751847351732022877987856,8511596051213531359430007568125568320099138968095328189522240303445119537184382650220285194773665,353595011656118440685056017081438381218,571203541823825910959723495408309499316241583527009733480194784095683363037902288896129142718559848342691,69726994851541248896450621998084655678252146426636930356469089855430097997372284661004172228225508516,69726994851541248896450621998084655678252146426636928528566192567152134042041744581514466078736098469,69726994851541248896450621998084655678252146426636930356469089855429854638172437929808527744517121190,371894766299277471010935108312897728071163714433192686637380830357529670460244576425614123572845850793446866130412711,8511596051213531359430007568125568320099138968095328189522240303607438237553923899110652597347496,69726994851541248896450621998084655678252146426636930356469089855430016887545746829051026503813407913,1039013189845401777274170845718453164074601924816324241885039099541638150061765699242423329962,69726994851541248896450621998084655678252146426636930356469089855430016867733868430972969155492422827,571203541823825910959723495408309499316241583527009733480194784095683362794473753525094665787148496643244,571203541823825910959723495408309499316241583527009733480194784095682698342774758022257807517136596346029,5138008103359584011919198528972083056883621817320476726905679195546037155418678034087942351474233464198374576,8511596051213531359430007568125568320099138968095328189522240303688488640551132980986395312104625,8511596051213531359430007568125568320099138968095328189522240304418655386282593116263889789625522,571203541823825910959723495408309499316241583527009733480194784095683363037902288894800941116454936356022,3046561925523681042521580407299258188358973148636714488933423762166214573471043129667833876046669044944627664220930024631,69726994851541248896450621998084655678252146426636930356469089855429854628268917615525500941171270841,394058394784749365567808673194967098917459628552048882869457241067184908974315448327746764898806757026982633679201466,69726994851541248896450621998084655678252146426636929991093680522704368466262953256499817998356423868,69726994851541248896450621998084655678252146426636929260342861857252909374324057212641350369583146173,571203541823825910959723495408309499316241583527009733480194784095683362956772650481522461022770843198654,69726994851541248896450621998084655678252146426636930356469089855430016887545746828888892519181558977,1039013189845401777274170845718453164074601924816324241885039099541640568503952960230088877250,69726994851541248896450621998084655678252146426636930356469089855429854638172437929808543140364264650,5376638963953664965218640149393801447895195066147718388117869040868779542776676796155543632648777341390810073030776169676,69726994851541248896450621998084655678252146426636930356469089855430828243351014781404103604390962466,30505942512518736718875538816247104,4753998062509238268276360881536,126832664776050021639913433315241183532232593339905534451567032012020797901751444232578433,109371047835201809750132762476666454565329508203923295647468594515829337058031688740331647236426540418,1955681867512130585283028716872026483137537022803580538487648394426873252924467546219419379075,1039013189845401777274170845718453164074601924816324241885039099541640568503952960230088877449,27259962848025286331165732187144046607675799698722351039523711216638581841093248263563,126832664776050023848539685547051515251459248941940538672287039185258977453599632897713554,69726994851541248896450621998084655678252146426636930356469089855430097997372283037528553160083350958,223313615651018622496693453110005937517020405706667324924129069029808727492311906556945840,1829385139413144555490704141634810459949604112710467575806702840993358364508753090334708311527,8238818232178627950955142249267357895064645604996209037575352026399496864522946465979094002278240821096588799]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 79223640766607379175741168473173191618962692727391230887274979610613670942352745696177891249144833652915132625310568180723580827301810086297320789014016043645366711203611635412664965786126141734271634672934769860368544668525480223147983016834571334662598861034115010920226614369536163565212022981594777469865717869401785380890068979822656647801660264254726234340324098651293337873374688812537687768027137038153125718150509872213655133496798858725295829266027000201338572181116522353817376037580105116023700271083404119456152374397721411107853003025965075345478847757357808266725210682770926247649498990672311554790476816247962237305270400289387309321938509832227344625036727042508447817970200744833784697800315114813676670068104220340841243735910690788876125606260468771577938914168203176797210114447438624975374404136419654340938130504324512402350463184416738236685902058995368503515129914670518951313847413049364917139961010436439026588978686323928278396575741970880134267691700752351050262392002604619164427782625505388971708999339939987958876004149453820897634345092635590581834632730445989919394594686849401802730984103817880156780778421542982336766716164659251691287781547867567265150930675238343658064206061799690977340366458207723513445769507619707859814685111771351773766145992663212589536545691345945674639034779395760342397643251237581637123304946492861156588333728106266966603890023205018948527042421116110341011407384091312790545523489199523462022695497736170663772392702948929797036064465573986086125443835803688893899608935225518252919886533174936037864220468301996161362402947515136868478567523825585256399566213478189048960524767585172541924465393176681903381072855554927162221720171259415396879344001816237074509155313915972144350967071811555236864836019353851841712234191406583544006871367060775159077738794112199740471847446352618113281969172476003054721864380631459825626872532915780234264621687776564764096091947968550566164995394434218556929983283908266730743580817935314435073702098845140623450360567455998644518233537063440544174847126753454742042673046602922495316836688311745469205317324867508828945883508474665461005093301068517715906497288499577905392489293445375689844202391655395033615619933203249563032218895554284049849133287851653893746459757383352800892792877045116082541826467840547391446007778047220714637704379515704905411688994115995689280159404792297268362253403971706917360634419940446842970933148055393232748248947520479616690049797217580054170373378692744027359498276950594417010652069398888572571148995654834304543192320657926725906859850635720925925514431258788102668517707488203861315179278246165439516667330761638549078831186001017123105160363290145471373292850686272776019155287412741844313260078139446024315586821415431280806212431239168437635985925611328638526788786210819896339431709959621578239411423404736859219630296513798773534341245360252213164188012994036115048226211106362245603576614178740905418729211883659636263220891012609084573)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [126832664776050023848539685547051515251459248941940538672287039185258977453599632897713728,895967623865973225473998194015477260827098255779162158309995741149797135430160841554369974285038161864257,109371047835208772397096444738093381370369162303953506255848331327493406639797236952529495080703206978,7339766774710052663082993387537059072971387988959301847775991101155023350585694363843928610716856857275770436,7339766774710052663082993387537059072971387988959703680366770464140795776042989392114346913064606375235135045,609280296867214286520520750936614928480015354159857974188118492335887695730980539949428232000903802103366,609280296867214286520520750936614928480015354159857974188118492335887695730980539950166263922028756182599,84326752191326328996149098851960625898490644875288972447494102437248946847754090398970501098550982358807733184074,371894766299277471010935108312897728071163714433192686637380830342555489925664443874754205660106347018542580991370828,656327998529500117824541033861548028307518928973110154799544560652927190280350605047793861044411892681180862895728205,7339766774710052663082993387537059072971387988959301823256062447300801616852141929438981672817030902338135631,1682412520169760777466297363884065855481426,126832664776050023848539685548256792368384696037291724854049386651215024392457391121213075,19489287279121817907780141314746976200637190180477596865798687946758551698334510327542,70000534789107595111427735054523805098726306653271401232623470701711155369440532728353348164568327927,573444380992369419152816005570277845508669712866392778488744380753336106245390866070054300765399789184760,60127387775379220124252410606555345791046667742890869783185225775511914119937233015436077287936001595632292833017,573444380992369419152815953689089487310848433669364956353899042527657273752015958047148828594884961216250,70000534789107595111427733244278559291722911974584155627707018829214685276814183947885194552698578683,135618056532604915489566489556791951937148772270292861590938970025526431147844345585649984995311331068,8511596051213531507661976625103541969938339344781382094349086073864400663565314241150426437232381,69726994908579254037311299051663307255859039905660488909036950800590143276093774672181144846772315902,70000534789107595111427735054965516864919898325808825689851545578924287788056199643943370155620411135,69726994908579254037311294529197389072487050296012623569944144725666673735837598990164871863150421760,70000534789107595111427728721812641108350922364936290288614212754291215736558008265868921569076684546,70000534789107595111427732339763290066738784248534791341129171132782147820052003574505419878458042115,69726994908579254037311299052546730788247227660593737741450755306760146668928346327301568388147554052,70000534789107595111427732339652862125189130818077435329375083973799191520894039565682439931606181637,70000534789107595111427735053309030323722945009691731151662680913128481987064155997303783086048257798,571203541823825910959723495408309499316241583527009733480194784095683362956772650480194133297886669154122,5358107963910847752079092590411,19974954502178250175510006791452855927297791890240631746111641049193277769635812452192,571203541823825910959723495408309499356684794938805549952154699575191443155306973870565466935655105931107,8511596051213531359430007568125568320099138968095328189587576513358724238241579225317539074647919,17200721430230537551976871223207794,126832664776050021639913433315240864755200430275430205308556860244167508407178537220548500,1039013189845401816173628138831699877794088503917920859858682459892891064679091518932716201931,8511596051213531359430007568125568320099138968095328189571242959746519216174444040354545503676411,40988778887906094378641009862660206621216619012656135191575552858096288566274042745833832567850315503039951509678829571516415]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 10270209596712090205216501458228205622720396082898801961776322849445040262450950078698497082893610475785802222206173494616672748631747995109308913929656696559863243438692049988277982556255873125936572168214592604742245827683479910649507464607077179378901736511941583380239931381506809166540587104400942693897697206032152572714548598513475075894095800551187443011762039160839471157976405339911640601887069811832670202459526934710983186148092144541019035676608477877947981286048691559005708143353870873052400695422961605684372526851183033428832022180106078559783770091618082459072491540471040496296018755758132437861097939280208956647404307468299919019066941204911254749816878529187292822469080494079831671345179132280329992764451661314644163222052004532110949781022854786735388970294305015216899248091697727481640627938371987572467829284080928497172027591727525023672230822353102701049541500683182480463820581047802622626262943214699933417923217407096847265445547899746469896160257286235677439062292400838723039578828652515935169212957932259455250608293653003615832023366485629538063938347152448007408074189451145930546826278695142918814550378591554364977254965645941257248183047579657926168956762865304129645901377125782445553071750576448167758352788679341042522056737438312006434915803898433489839698887925243353378770422752149936939366297374000928935676438081837917769490834218147516332668194837778136855787815883572074338004707500372886400724997815726817360932460132603743171916676465149104462864920224353247583348495167427915138361998014359470299122355364934736946385138158016933450832739927801253928274328869756333125834846529899180464533839189520542587775426404851749349395226683198075239424409332178906952361381641294416221944229087890489158333062298734063950273333578531287009298335976451778244791853261582706420470933474866561206955861681799250399342918605938376477795837689299983060427230541170494535003736117200888997148857372636323166201341415378101452257297798018600177398833250124256782725713794381334338315952308622375233179346319372381271790159250090504563205182526010540636834846659367292832433783411858867238607270094262224554624994085979276117677281555077746733855712171510609507184561918203095187278982482535693439187885429308380927295299063797752650721836494014939690820131337975885229277894145708128775628427711820140217441002654164394711941592619379086754303087211281921416590523179914179239514247114084583286417312535453908035191726845482849762212486791084107387787140110904667281709465613559962809627219969164352888090490523019669017534888389296524310435259654453872174464075943746017508603035407124184443864574806410055739964629539460019410388279023427442835075168259417485114248443170316268091945424111482111555074188265760123932997327693166791112587777713290823816137502871963141053993464971409414905083237565299847563236834120524318853175857965780930428371597794015643456401063677472716851340155228609836416737284785814230333998109333999847711937983848978439528714720617711958052434365648644840112075050493)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1110983119115099467690528793625928821564972296180170679741597041568544996039578985095659377279477462706365,1039013190695334286053646884583005480485751366656280133936979476895594200627683064230992521417,8511596051213531359430007568125568320099138968095328189522240304418764333469859222680182817138890,143546840409936371068304888662162027669621843041335161468630718285955961526121384345799898178219256012,145734091134719382992677390889279649034975012472228373905056488892365914525320760269023411355242309837,141359589685153359143932386435044406304268673610441949032204947679546008526922008422576385001196202190,4679299414620781862582054874384871418398651052253665667361211238107663602798693717221352247476211073423616207,1039013189845401777274170845718453164074601924816324241885039099660492483977126346427193206992,69726994851541248896450621998084655678252146426636930356469155193633853675011520211346580781521807569,1039013189845401777274170845718453164074601924816324241885039099660480393833252297416764401874,69726994851541248896450621998084655683189061882178411859393884225487236713290678899947193211449092308,8511596051213531359430007568125568320099138968095328189522240304418685101678648948038645361780951,4679299414620781862582054874384871418398651052253263687629898363603383752174421196193527071207236536908228824,126832664776050021639913433315240864755200430275430205308232311970273485323115812693846233,38332820804573445018272193530960866659521749420058736129088716166962872405261543055485617181546735648563393571034,1039013189845401777274170845718453164074601924816324241885039099660500946162643686058025396443,69726994851541248896450621998084655681543557324857205817238915042929886208320034949129156421652424924,17756431249282410461685892103380120405799055944014492474443017910579495987535868769808215223412957,6917763029367879504933671756492546747432928250158090461488214641131148618437058502024428537952833324613478628,24345959509686140585078796081805773467243207278107945668928218971105812411347531573589,1039013189723599610912185253143253234183915010933977470687961821423711285292735665047850821976,329669314529127008577261581697711352153,571203541823825910959723495408309499316241583527009733480194784095683362956772650480194259420666468084058,610787616070482666403078627707990484861094051288378444590548694283871234744592262852985127708647415556300444293769651,1039013189845401777274170845718453164074601924816324241885039099660480393833162205629518031316,16575283940783224301400948454511697840673579921899387583920969332150195270526697581013,571203541823825910959723495408309499316241583527009733480194784095683363037902288896129142718562264263126,69726994908581740775147312230781800361026465313722040333320268330644698398700152837883136755556788727,4679299414620781862582054874384871418398651052253263736669755671311887115984487577450861860984474401266313727]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1024640083518891773224462917429264646933646353831969237336170907298267868151209351098911745680667485337989659084759196060173424228516921059684995631864645404930087310891178432761513224165532896713220787811510397497401048754075349175861977723140902411785500909471714916518826601492028970441694888684857155345161479340823088376796236134025961650708071037234420245358957500652795444017678504719496477951112355875629188397262656201047866556856037539210197690006746357079527140298491496762257378185539672699005402214251484511897786469475549064222428150772386564465441650599292660032090453160995040177951769023612038257873881360286212890205460291594975276127639307619277023949642467797375179371633257993728833889760333093738290223741302258841106167112450310704240694378881131487311661359320834142145473840482138219685536120886652371429178256760452013739416148508115996538294550410949462828317824955116614157828211648474928543855582754858722755963386186161159101357990447596746018906370177596041891593239515699977775038099091124366190165841584674844522913152614624644455868211219261656183603142368772035733142706194234490098033392551462152682144704357829148657896249045032352858087090967753171201296434936019625474015426928927694865028128893704547886571701495313817103993810154130846908404447314856934952321042019554447341390944133509328413697839793123797508059320471733700031927082786756174287967050399677553766300119541174569720719162282153286304315255275605534638628628854840282650874405097112771474704764740146110513340101574720868533302900053426972357595232546173938665171388212101254260676222125416142833898593512864774377348399930242678957702024895475756279787079564808403400689001929863532007988599982000739582906960066681954108455545740659342970957284302331551225114785888019584649910342705521262966030573617050440986958932153599869132783807287470537578096233940452830355019156332851466503318981746544979389589389080731635038629117593641250378909190443118918022180457373440960941775097014606295132121784539035522565231139249922213297882543153321763371735126593785550310137071624305539902275706627073510074428655258118832637851046908861733046237975293437272856886002963534756818301335263121296324395014061719409885708524802273280145487612303701725903401646621205408640380305936017852478891165528117343939318581369805044471180916955733180974409025128687048288365393902217691288979107772533522287611457979181064965348835487459174051154477904637932779656323318839128710078821355058395095017324889890095693529918793574916513803222456957272459611727779450708038774508954494685819906597022560743110246249779869182604056917005581299816294127255777940852459551321368816340095929880641820236057346083058274225591255412561253697258827226090587687005414129144990404849140165578183553834807493615933479920242929688788800053831620476091525704897437909481540864036809083845992397966209131505843647896533136183539825764712793195520319560402206559493398472002364663818881097)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [571203541823825928366522570380862422380023621204084406486178102642572559838006290287543112204178260339249,571203541823825928366522570380861870199864439024398995189118296591844284075024824101349397920371355789874,69726994851541248896450621998084830927778912033300695321456873736306769976762806567585752151620692533,571203541823825928366522570380862422380023620802227295778161262648413368990543614922302864628705363339831,126832664776050025284102925679488782998975256361594001321040657980800371436461165536979519,571203541823825910959723495408309499316241583527009733480194784095683363443580196366546548545569949854281,8511596051213531359430007568125568320099138968095328189522240304418675198158334664996446168787530,1039013189845401795367568455247350789921467195150613547371117594200085212755441791502488021815,8544987156874335745385584079721855664407429792051684010242932251413139730125857093561093990755130,8511596058176724861827752964148861120905347490723370916807974780764444480650102212008819573238588,1039013190695371341334987914228163345353459288916314799091708518284235851582634430603861273407,1039013190695371341334988183835860150994365924705473711914638086898799516343461303308813183808,126832664879801548590290427445694555433956317989251019361166205750928848791450445590670146,8511596058176178471351475499427285252267554913690532541192428109345197483038345792168019881995075,573444380992426461632773316777803932241502155249693729739221191565248139691776896902136067005708735982405,69726994908583730371649804365139838110553761461155722574135830873752184833177013600495093710460136317,371894766299277471011535858743309842114346965673956041501518466332386182677607226505952354617664235656654126514809755,15578613991257154754108946268564380,8511596058176178471333382212245697906103017323450091835375234141307309938590213544638407919119305,249905005610817709242132483662895360970,1039013190695334286051438258330773669835294021049547591435076499235604577790751529169305316315,38483200975584932443715002458531255884430250859827563852307365086835755752291499822151562368952022465265403014112,8511596058176724861827749540842224962650848412796976409508673658613501494763247775414624544992225,38483200975584932143333652022638049542589047032630007450379602939820374019026802902462056025969868845024880471035,8511596058176178471333382212313102710690636675281502329099547721084853661748103228269993681595391]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1420297154778697416021451638860672435107987658541191746821250389392226862871595840689389441725388747661317291569729591199472088877504023659700917217526390154378101797130453406553366019066323308508436019616138177533489222066158708656452129844097588621195847336275746430756819259475233031895854056998755742513808708720223628191108364725093815573209657773564549070508588130690680373083379591980526283767164086934597130461573847631464428355602538682397978314333736977806059613407502652741187494552021080241812942805465441361115096768098620296285178425431236763077804678410605511911744645387940861571280206778758590977431165242150952259071816613529438693702755086641643391878422577277199630527799458712760303255589812418189760353936791215574111197051425677704830181884711313296355411614030879493597881575436366103786261593090553034380492423949473463390345656398071718631502117486283459430396706146246938468675134592078731827669214060739227432052596635158517754988088961452275215770602664540028394699375688563021503899656301137341476869458416537213065698368444982601956778051557485132011485860499591091127483694811232320333627637111584000736928941173873004403443474174696120072026359669911162806258413848871489204074431813776057580456994768570157684016588940077788375703873328015296633513278341595257687400902050206371062725750635764983440047362771532977130621711069026893915037322629095024182323124841186992054788421627327551693507119409158508640506225525638408969071540891204228630239591856728105934053540755634429504148071151825045656094818613133603538131416104335661435939757781430094341488878588350802136104272912835705359678168765019034187609207738392347876325584645156200644553093541376409111434368426898064272411675852464267193616047173973962146264820957979329146327847335817926656396284102359354082365068074224101782815633862169317160741287004896035468570711669912178729365697175645440955946091824034324506895350634475861080658708654296775909286819064960407519693955902177440351555843496211389646046954953343986398531095225392884947091459912445157579089478635443376541725084467216567918361281918148675432332130956940543897136577315632918690589465170930216233813644269123171274915379947887665793398718720341243883472344991989487562926997014017257940237467290125646430721111151410401194373933028611522867712332649837785356893156703524284001240621596815638068543450585736455797334514438917119958284859866330086614753775259862212283215650587843870787923052449880376879252573665781688768610607951276619038963456830671703955748562579282998540553286187063818591466165506098640486617295154948926869675472445410686438850120414373650472511549225121691618657014537151846072825441959927833340267990293454745245783536769802407549899400147487230957326915297557441897603205616666829289286186803471905054471156936083866841045878162754916885917154888654922873728380206601246423199849418230531099099426927137797640645403541944247718353626037521208960234538881011324703293833332)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1889953982473165119289061923552168380546576235822293241444711565168087369762581710]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 207 s14 11264 (Replay.Compact.unpack 207 11264 75533586953547486639800100216561363292904737250512228147247126516275604391406618651463929384908373427509314139454259510174197811551449767045161689523196495942629079333968605090695922799441999761137800277246275793665306375181226091237670710416223823109600190107777214847020536062934117758082388019451268602832074186265385571949400255205067411127300530522061772538115542936636173500576233382942206587652176112740501994421452813630873041631445715916623535933191714033602631605330246449324360740141709990459079330749216932393534944055942244255655110818465283426184203049999714333572406089462443639376656078388655149565628026812386974478985217356664114007854561429704591980048836342894392878381510881183228787219110990522677266974657231389948572093243636607043791891042230902319204142699376124187038356935747021714291819912231977214766729749858382121191417069239756847971973764244361180825240169195808111384377230320784967955175620893655098228231835453235405980602922837929430434762220504267009768575054627038666701056967948663097490181187495425026161190728175273566026951815974938125365137173278922331858350946204673391690712610665844211940197157163673867909012771839502185787587689349997217809000592306612119805)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923695490278496079352815008429345334561717047739994907536575954952 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11470
  rw [show get s15 11470 = 61514547676923695490278496079352815008429345334561717047739994907536575954952 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923695490278496079352815008429345334561717047739994907536575954952)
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
    (b76 : f 76 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923695490278496079352815008429345334561717047739994907536575954952 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923695490278496079352815008429345334561717047739994907536575954952 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=168 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b56,b60,b61,b62,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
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
