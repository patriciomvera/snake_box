import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72020360470531) (leaf 72022507954179)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545476112387))) (.fork (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4309253) (leaf 4342021)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 8246941245443)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40134925950981)))) (.fork (.fork (leaf 40134926016521) (leaf 57729259741193)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 44535522664463) (leaf 4260111)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831885) (leaf 18143082831881)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44531361898505) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4374801) (leaf 29139004465157)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64327134912533) (leaf 4325653)) (.fork (leaf 688339999733882083300511727622) (leaf 688339998553290462583100424198))) (.fork (.fork (leaf 65426780774423) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4325655))))) (.fork (.fork (.fork (leaf 4342039) (leaf 85216110813211)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4227357)) (.fork (leaf 4243741) (leaf 4325661))) (.fork (.fork (leaf 18144022454287) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 53328528793617) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))))) (.fork (.fork (.fork (leaf 4358439) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 58827026571307))) (.fork (.fork (leaf 58827831877675) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4358443))))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4309293)) (.fork (leaf 4358445) (.fork (leaf 4374829) (leaf 25841409253391))))) (.fork (.fork (.fork (leaf 34637770711055) (leaf 61026049777679)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 757673105447744465411428859922) (.fork (leaf 31339772813363) (leaf 4325683)))) (.fork (.fork (leaf 64325255864341) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (leaf 767577834835439090877182820374))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151))))) (.fork (.fork (.fork (leaf 4358455) (leaf 35737953558581)) (.fork (leaf 31339772813353) (leaf 35737953558569))) (.fork (.fork (leaf 35737953542185) (leaf 772530199529286403885239795736)) (.fork (leaf 4374841) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823216705591)))) (.fork (.fork (leaf 69823216672815) (leaf 70927023349823)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849))))) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734143692805)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541))) (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 807196751205625974773244248070) (leaf 48934106505287)))) (.fork (.fork (leaf 4211015) (leaf 4391239)) (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 812149115899509319876720754696)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342091)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391243) (leaf 51132458688581)) (.fork (leaf 59929625468997) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 52232104534087) (.fork (leaf 43435743043599) (leaf 52232104534031)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 4211023)) (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 44535523155985))))) (.fork (.fork (.fork (leaf 53331750412361) (leaf 44535523123217)) (.fork (leaf 53331750412305) (leaf 53331750395977))) (.fork (.fork (leaf 44535388905489) (leaf 53331750395921)) (.fork (leaf 53331750363153) (.fork (leaf 62128917192721) (leaf 50033618231379)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)) (.fork (leaf 836910939368709852820780105746) (leaf 4325715))) (.fork (.fork (leaf 51132995625029) (leaf 64327403610181)) (.fork (leaf 48933972254741) (.fork (leaf 117103961743429) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 53332690018391) (leaf 4211031)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 53332287348809) (leaf 53332287332425))) (.fork (.fork (leaf 851768033450220264447797690392) (leaf 4276569)) (.fork (leaf 4325721) (.fork (leaf 52233044189211) (leaf 51133398212635))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605901) (leaf 53332555767885)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 70926889394269))))) (.fork (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 69825498701915) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451407) (leaf 69825364418639)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023611999) (leaf 70925010313249)) (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (leaf 4325729))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801751228515) (leaf 876496006111077417330701516834)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 59930162520133) (.fork (leaf 61029942616163) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 57731273269289) (leaf 57731139051561)))) (.fork (.fork (leaf 62129453998121) (leaf 891386950410734484999266664520)) (.fork (leaf 4276585) (.fork (leaf 4358505) (leaf 4391273)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 59930565173323) (leaf 67627146567755)) (.fork (leaf 67627146567723) (leaf 58830516477995))) (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 64329148555347) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 68727329415221) (leaf 64329148440629)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 69826975260759)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826975260727) (leaf 69826975162455)) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (.fork (leaf 4301323) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630683)))) (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 70927023841403)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084797)) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293))))) (.fork (.fork (.fork (leaf 70927023824959) (leaf 70927023792239)) (.fork (leaf 69827243728959) (leaf 69827243663423))) (.fork (.fork (leaf 69827243532351) (leaf 945862961526514563876414799934)) (.fork (leaf 4235779) (.fork (leaf 70927023841377) (leaf 70927023841345)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 30] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023611969)) (.fork (leaf 70926889525345) (leaf 70926889394241))) (.fork (.fork (leaf 74225961426947) (leaf 80823031193603)) (.fork (leaf 80823165411331) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 108311358775427)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 83022322917507) (leaf 109410601984131))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 970605443289473469417939566600)) (.fork (leaf 4424073) (leaf 4456841))) (.fork (.fork (leaf 85221614641283) (leaf 980510172086854270676569718796)) (.fork (leaf 4505997) (.fork (leaf 131405532487823) (leaf 85222151577731)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 134704470073493) (.fork (leaf 87421443301511) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919)))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 119307817394327) (.fork (leaf 101715631349909) (leaf 119307817394325)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101715094446217) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 106115288539289) (leaf 136903761797273))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (leaf 4571545))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 121506840682651) (leaf 105014166282395))) (.fork (.fork (leaf 105014032031895) (leaf 106113677910169)) (.fork (leaf 106113677893785) (.fork (leaf 1030033819615609698666218127392) (leaf 4571553))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 1039938548413022026771641434148) (leaf 4424101)) (.fork (leaf 4473253) (.fork (leaf 1044890913106860332580175134758) (leaf 105015642808487)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4506023)) (.fork (leaf 129204361732267) (leaf 95119232770093))) (.fork (.fork (leaf 103915460059181) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 130303739076653)) (.fork (leaf 130304812884013) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)))) (.fork (.fork (leaf 4506029) (leaf 131404458746027)) (.fork (leaf 105015105871919) (.fork (leaf 131404458745903) (leaf 1064700371882249584611865772078)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (.fork (leaf 106114751783085) (leaf 132503030849709)) (.fork (leaf 132503030833321) (.fork (leaf 132504104607917) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1074605100974796305447552958514)) (.fork (leaf 4407731) (.fork (leaf 4571571) (leaf 134702322327605)))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 4571573)) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 135802505322647))))) (.fork (.fork (.fork (leaf 135801968320663) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)) (.fork (leaf 136905775063223) (.fork (leaf 4407735) (leaf 106115288719541)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (.fork (leaf 136901614297241) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 103916399665325)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902))) (.fork (.fork (leaf 4555199) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 4473285) (leaf 4538821))))) (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 114912858284231) (leaf 4407751)) (.fork (leaf 4587975) (.fork (leaf 114912455598217) (leaf 1129071441495734758279226654792)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 132506789224649) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 132507191877839) (leaf 132505178595529))))) (.fork (.fork (.fork (leaf 1148876064014398190837610709072) (leaf 4506065)) (.fork (leaf 1153833264669805403740172337234) (leaf 4407763))) (.fork (.fork (leaf 4440531) (leaf 4522451)) (.fork (leaf 4587987) (.fork (leaf 134704470319253) (leaf 134705007206549)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 122, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 4473301)) (.fork (leaf 135804116066455) (.fork (leaf 135804115673175) (leaf 1163737993836125587323841855574))))) (.fork (.fork (.fork (leaf 136905775325399) (leaf 4407767)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 136903762043081) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 121510733439131)) (.fork (leaf 138003542139035) (leaf 138003407855771))) (.fork (.fork (leaf 139103053766869) (leaf 139103053717709)) (.fork (leaf 139103053717661) (.fork (leaf 1178595087991454503741959667804) (leaf 1178586625400023222798062420060))))) (.fork (.fork (.fork (leaf 4424157) (leaf 4563499)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705544192197)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 135805190037703)) (.fork (leaf 135805190037671) (leaf 136905372803303))) (.fork (.fork (leaf 132506789404873) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 141303956250857)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962027) (leaf 138004481728683)))) (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 139104127393965) (leaf 132507192090831)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (.fork (leaf 132507192107241) (leaf 141303419363565)) (.fork (leaf 141303419347177) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (leaf 134706483716275))) (.fork (.fork (leaf 138005287166179) (leaf 135805995344051)) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 139104933028083))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 134706483601589) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092))) (.fork (.fork (leaf 141304224751861) (leaf 4473333)) (.fork (leaf 4522485) (.fork (leaf 136905775538391) (leaf 136905775538359))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (leaf 135805995245751))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 4456951)) (.fork (leaf 4522487) (.fork (leaf 4588023) (leaf 141303956300021)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775554793) (leaf 136905641238745)) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4522493)) (.fork (leaf 4588029) (.fork (leaf 4432411) (leaf 141304224751857))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 99517546799151)))) (.fork (.fork (leaf 117109733105711) (leaf 118209513185331)) (.fork (leaf 138000722780211) (.fork (leaf 100617461096501) (leaf 138000991215671)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 41 (by decide)),(uniqueC h sub rfl (by decide) 24 42 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003004481621) (leaf 138003138699351)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 12885426187))))) (.fork (.fork (.fork (leaf 12886040640) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13825564750) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 9663963152)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 1 35 0 (by decide)),⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 1335443) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 16 1 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422977096)) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12885426211)))) (.fork (.fork (leaf 12886237248) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825761358) (leaf 16643981347)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 26 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 100067638165556))) (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩,⟨(jointC h 25 0 32 1 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 105565330604086) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 136351656640566) (leaf 138550679928886))))) (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336)))) (.fork (.fork (leaf 117660629778496) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 13422362691) (leaf 13423370312)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (leaf 16643981379))) (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 113263120072776) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 136352864600136)) (.fork (leaf 138551887888456) (leaf 136353267253326))) (.fork (.fork (leaf 138552290541646) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 136353804124246) (leaf 138552827412566)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2433035))) (.fork (.fork (leaf 2465803) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771))))) (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (.fork (leaf 2891787) (leaf 3121163)))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 19932512272)))))) :=
  ⟨⟨⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 22348431376) (leaf 22482649104))) (.fork (.fork (leaf 23019520016) (leaf 23690608656)) (.fork (leaf 27448705040) (.fork (leaf 28925100048) (leaf 29327753232))))) (.fork (.fork (.fork (leaf 29461970960) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 33354285072) (leaf 33891155984)))) (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2433171) (.fork (leaf 2482323) (leaf 2629779)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 37 0 (by decide)),(endpointC h 7 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 42 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 11 1 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695315) (leaf 2793619)) (.fork (leaf 2810003) (leaf 2891923))) (.fork (.fork (leaf 3121299) (leaf 3137683)) (.fork (leaf 3350675) (.fork (leaf 3514515) (leaf 3580051))))) (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 4169875)))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2465827)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 35 0 (by decide)),(endpointC h 8 1 41 0 (by decide))⟩,⟨(endpointC h 8 1 42 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩,⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 21 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2482211) (leaf 2531363)) (.fork (leaf 2547747) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 2727971) (leaf 2891811))))) (.fork (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (leaf 18322145326))) (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 23690854446) (leaf 25569902638)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩,⟨(endpointC h 16 0 26 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133305390) (leaf 33354530862)) (.fork (leaf 33891401774) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 23690903604) (leaf 25569951796))))) (.fork (.fork (.fork (leaf 30133354548) (leaf 33354580020)) (.fork (leaf 33891450932) (.fork (leaf 18322210870) (leaf 20201259062)))) (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 23690919990) (.fork (leaf 25569968182) (leaf 30133370934)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 59 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 33891467318)) (.fork (leaf 18322292800) (leaf 19127599168))) (.fork (.fork (leaf 19932905536) (leaf 20201340992)) (.fork (leaf 20335558720) (.fork (leaf 20738211904) (leaf 21543518272))))) (.fork (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 22483042368) (.fork (leaf 22885695552) (leaf 23019913280)))) (.fork (.fork (leaf 23691001920) (leaf 25570050112)) (.fork (leaf 25704267840) (.fork (leaf 27449098304) (leaf 28925493312)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 13 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 21 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩,⟨(endpointC h 31 0 38 0 (by decide)),⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩,⟨(endpointC h 31 0 62 0 (by decide)),⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29328146496) (leaf 30133452864)) (.fork (leaf 30670323776) (leaf 31475630144))) (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34159984704) (.fork (leaf 2236483) (leaf 2236611))))) (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2744387)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 61 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2891843) (leaf 3678275)) (.fork (leaf 3678403) (leaf 4071491))) (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4169795) (.fork (leaf 18322358344) (leaf 19932971080))))) (.fork (.fork (.fork (leaf 20335624264) (leaf 21543583816)) (.fork (leaf 22080454728) (leaf 23691067464))) (.fork (.fork (leaf 27449163848) (leaf 28925558856)) (.fork (leaf 29328212040) (.fork (leaf 29462429768) (leaf 30133518408)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 32 0 61 1 (by decide)),⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩,⟨(endpointC h 35 0 25 1 (by decide)),⟨(endpointC h 35 0 26 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354743880) (leaf 33891614792)) (.fork (leaf 34160050248) (leaf 18322407502))) (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 30133567566) (leaf 33354793038))))) (.fork (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 27449262164) (leaf 30133616724)))) (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 30133633110) (.fork (leaf 18322751608) (leaf 19933364344)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩,⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 11 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20201799800) (leaf 20336017528)) (.fork (leaf 20738670712) (leaf 20872888440))) (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 22349283448) (.fork (leaf 22483501176) (leaf 23691460728))))) (.fork (.fork (.fork (leaf 25704726648) (leaf 26241597560)) (.fork (leaf 27449557112) (.fork (leaf 28925952120) (leaf 29328605304)))) (.fork (.fork (leaf 29462823032) (leaf 30133911672)) (.fork (leaf 30670782584) (.fork (leaf 31476088952) (leaf 33355137144)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 21 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩,⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩,⟨(endpointC h 59 0 37 0 (by decide)),⟨(endpointC h 59 0 38 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 62 0 (by decide)),(endpointC h 59 0 2 1 (by decide))⟩,⟨(endpointC h 59 0 11 1 (by decide)),⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 26 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩,⟨(endpointC h 59 0 35 1 (by decide)),⟨(endpointC h 59 0 41 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34160443512) (leaf 17517478012)) (.fork (leaf 18322784380) (leaf 19933397116))) (.fork (.fork (leaf 20201832572) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 20872921212) (leaf 21544009852))))) (.fork (.fork (.fork (leaf 22080880764) (leaf 22349316220)) (.fork (leaf 23691493500) (.fork (leaf 27449589884) (leaf 28925984892)))) (.fork (.fork (leaf 29328638076) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 1 0 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 21 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 37 0 (by decide))⟩,⟨(endpointC h 61 0 47 0 (by decide)),⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72020360470531) (leaf 72022507954179)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 11545476112387))) (.fork (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4309253) (leaf 4342021)))))) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 8246941245443)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40134925950981)))) (.fork (.fork (leaf 40134926016521) (leaf 57729259741193)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646))) (.fork (.fork (leaf 44535522664463) (leaf 4260111)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831885) (leaf 18143082831881)))))) (.fork (.fork (.fork (.fork (leaf 44531361898505) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4374801) (leaf 29139004465157)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327134912533) (leaf 4325653)) (.fork (leaf 688339999733882083300511727622) (leaf 688339998553290462583100424198))) (.fork (.fork (leaf 65426780774423) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4325655))))) (.fork (.fork (.fork (leaf 4342039) (leaf 85216110813211)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))))) (.fork (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4227357)) (.fork (leaf 4243741) (leaf 4325661))) (.fork (.fork (leaf 18144022454287) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 53328528793617) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))))) (.fork (.fork (.fork (leaf 4358439) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)))) (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 4227369) (leaf 4260137)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 58827026571307))) (.fork (.fork (leaf 58827831877675) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4358443))))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4309293)) (.fork (leaf 4358445) (.fork (leaf 4374829) (leaf 25841409253391))))) (.fork (.fork (.fork (leaf 34637770711055) (leaf 61026049777679)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 757673105447744465411428859922) (.fork (leaf 31339772813363) (leaf 4325683)))) (.fork (.fork (leaf 64325255864341) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4227381))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4374837) (leaf 767577834835439090877182820374))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151))))) (.fork (.fork (.fork (leaf 4358455) (leaf 35737953558581)) (.fork (leaf 31339772813353) (leaf 35737953558569))) (.fork (.fork (leaf 35737953542185) (leaf 772530199529286403885239795736)) (.fork (leaf 4374841) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373))))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956079) (leaf 69823216705591)))) (.fork (.fork (leaf 69823216672815) (leaf 70927023349823)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849))))) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734143692805)))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541))) (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4391237) (.fork (leaf 47834058006599) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 807196751205625974773244248070) (leaf 48934106505287)))) (.fork (.fork (leaf 4211015) (leaf 4391239)) (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 812149115899509319876720754696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342091)))))) (.fork (.fork (.fork (.fork (leaf 4391243) (leaf 51132458688581)) (.fork (leaf 59929625468997) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 52232104534087) (.fork (leaf 43435743043599) (leaf 52232104534031)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 4211023)) (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 44535523155985))))) (.fork (.fork (.fork (leaf 53331750412361) (leaf 44535523123217)) (.fork (leaf 53331750412305) (leaf 53331750395977))) (.fork (.fork (leaf 44535388905489) (leaf 53331750395921)) (.fork (leaf 53331750363153) (.fork (leaf 62128917192721) (leaf 50033618231379)))))) (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)) (.fork (leaf 836910939368709852820780105746) (leaf 4325715))) (.fork (.fork (leaf 51132995625029) (leaf 64327403610181)) (.fork (leaf 48933972254741) (.fork (leaf 117103961743429) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 53332690018391) (leaf 4211031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 53332287348809) (leaf 53332287332425))) (.fork (.fork (leaf 851768033450220264447797690392) (leaf 4276569)) (.fork (leaf 4325721) (.fork (leaf 52233044189211) (leaf 51133398212635))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605901) (leaf 53332555767885)))))) (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 70926889394269))))) (.fork (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 69825498701915) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451407) (leaf 69825364418639)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023611999) (leaf 70925010313249)) (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (leaf 4325729))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801751228515) (leaf 876496006111077417330701516834)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 59930162520133) (.fork (leaf 61029942616163) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 57731273269289) (leaf 57731139051561)))) (.fork (.fork (leaf 62129453998121) (leaf 891386950410734484999266664520)) (.fork (leaf 4276585) (.fork (leaf 4358505) (leaf 4391273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930565173323) (leaf 67627146567755)) (.fork (leaf 67627146567723) (leaf 58830516477995))) (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 64329148555347) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 68727329415221) (leaf 64329148440629)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 69826975260759)))))) (.fork (.fork (.fork (.fork (leaf 69826975260727) (leaf 69826975162455)) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (.fork (leaf 4301323) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 137997233119347) (leaf 69827243630683)))) (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 70927023841403))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084797)) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293))))) (.fork (.fork (.fork (leaf 70927023824959) (leaf 70927023792239)) (.fork (leaf 69827243728959) (leaf 69827243663423))) (.fork (.fork (leaf 69827243532351) (leaf 945862961526514563876414799934)) (.fork (leaf 4235779) (.fork (leaf 70927023841377) (leaf 70927023841345)))))) (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023611969)) (.fork (leaf 70926889525345) (leaf 70926889394241))) (.fork (.fork (leaf 74225961426947) (leaf 80823031193603)) (.fork (leaf 80823165411331) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 83022322917507) (leaf 109410601984131))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 970605443289473469417939566600)) (.fork (leaf 4424073) (leaf 4456841))) (.fork (.fork (leaf 85221614641283) (leaf 980510172086854270676569718796)) (.fork (leaf 4505997) (.fork (leaf 131405532487823) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 134704470073493) (.fork (leaf 87421443301511) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919)))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 119307817394327) (.fork (leaf 101715631349909) (leaf 119307817394325)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101715094446217) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 106115288539289) (leaf 136903761797273))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (leaf 4571545))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 121506840682651) (leaf 105014166282395))) (.fork (.fork (leaf 105014032031895) (leaf 106113677910169)) (.fork (leaf 106113677893785) (.fork (leaf 1030033819615609698666218127392) (leaf 4571553))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 1039938548413022026771641434148) (leaf 4424101)) (.fork (leaf 4473253) (.fork (leaf 1044890913106860332580175134758) (leaf 105015642808487))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4506023)) (.fork (leaf 129204361732267) (leaf 95119232770093))) (.fork (.fork (leaf 103915460059181) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 130303739076653)) (.fork (leaf 130304812884013) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)))) (.fork (.fork (leaf 4506029) (leaf 131404458746027)) (.fork (leaf 105015105871919) (.fork (leaf 131404458745903) (leaf 1064700371882249584611865772078)))))) (.fork (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (.fork (leaf 106114751783085) (leaf 132503030849709)) (.fork (leaf 132503030833321) (.fork (leaf 132504104607917) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1074605100974796305447552958514)) (.fork (leaf 4407731) (.fork (leaf 4571571) (leaf 134702322327605)))) (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 4571573)) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 135802505322647))))) (.fork (.fork (.fork (leaf 135801968320663) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)) (.fork (leaf 136905775063223) (.fork (leaf 4407735) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (.fork (leaf 136901614297241) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 103916399665325)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 106115691405495) (leaf 106115691405487))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902))) (.fork (.fork (leaf 4555199) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 4473285) (leaf 4538821))))) (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 114912858284231) (leaf 4407751)) (.fork (leaf 4587975) (.fork (leaf 114912455598217) (leaf 1129071441495734758279226654792)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 132506789224649) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 132507191877839) (leaf 132505178595529))))) (.fork (.fork (.fork (leaf 1148876064014398190837610709072) (leaf 4506065)) (.fork (leaf 1153833264669805403740172337234) (leaf 4407763))) (.fork (.fork (leaf 4440531) (leaf 4522451)) (.fork (leaf 4587987) (.fork (leaf 134704470319253) (leaf 134705007206549)))))) (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 4473301)) (.fork (leaf 135804116066455) (.fork (leaf 135804115673175) (leaf 1163737993836125587323841855574))))) (.fork (.fork (.fork (leaf 136905775325399) (leaf 4407767)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 136903762043081) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 121510733439131)) (.fork (leaf 138003542139035) (leaf 138003407855771))) (.fork (.fork (leaf 139103053766869) (leaf 139103053717709)) (.fork (leaf 139103053717661) (.fork (leaf 1178595087991454503741959667804) (leaf 1178586625400023222798062420060))))) (.fork (.fork (.fork (leaf 4424157) (leaf 4563499)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 135805190037703)) (.fork (leaf 135805190037671) (leaf 136905372803303))) (.fork (.fork (leaf 132506789404873) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 141303956250857)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962027) (leaf 138004481728683)))) (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 139104127393965) (leaf 132507192090831))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (.fork (leaf 132507192107241) (leaf 141303419363565)) (.fork (leaf 141303419347177) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (leaf 134706483716275))) (.fork (.fork (leaf 138005287166179) (leaf 135805995344051)) (.fork (leaf 138005018599603) (.fork (leaf 133605898215603) (leaf 139104933028083))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 134706483601589) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092))) (.fork (.fork (leaf 141304224751861) (leaf 4473333)) (.fork (leaf 4522485) (.fork (leaf 136905775538391) (leaf 136905775538359))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (leaf 135805995245751))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 4456951)) (.fork (leaf 4522487) (.fork (leaf 4588023) (leaf 141303956300021)))))) (.fork (.fork (.fork (.fork (leaf 136905775554793) (leaf 136905641238745)) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4522493)) (.fork (leaf 4588029) (.fork (leaf 4432411) (leaf 141304224751857))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 99517546799151)))) (.fork (.fork (leaf 117109733105711) (leaf 118209513185331)) (.fork (leaf 138000722780211) (.fork (leaf 100617461096501) (leaf 138000991215671)))))) (.fork (.fork (.fork (.fork (leaf 138003004481621) (leaf 138003138699351)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 12885426187))))) (.fork (.fork (.fork (leaf 12886040640) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13825564750) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 9663963152)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 1335443) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))))) (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422977096)) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12885426211)))) (.fork (.fork (leaf 12886237248) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825761358) (leaf 16643981347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 100067638165556))) (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476)))))) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 105565330604086) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 136351656640566) (leaf 138550679928886))))) (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336)))) (.fork (.fork (leaf 117660629778496) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 13422362691) (leaf 13423370312)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (leaf 16643981379))) (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 113263120072776) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 136352864600136)) (.fork (leaf 138551887888456) (leaf 136353267253326))) (.fork (.fork (leaf 138552290541646) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 136353804124246) (leaf 138552827412566)))))) (.fork (.fork (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (leaf 2433035))) (.fork (.fork (leaf 2465803) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771))))) (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (.fork (leaf 2891787) (leaf 3121163)))) (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 19932512272))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 22348431376) (leaf 22482649104))) (.fork (.fork (leaf 23019520016) (leaf 23690608656)) (.fork (leaf 27448705040) (.fork (leaf 28925100048) (leaf 29327753232))))) (.fork (.fork (.fork (leaf 29461970960) (leaf 30133059600)) (.fork (leaf 30669930512) (.fork (leaf 33354285072) (leaf 33891155984)))) (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2433171) (.fork (leaf 2482323) (leaf 2629779)))))) (.fork (.fork (.fork (.fork (leaf 2695315) (leaf 2793619)) (.fork (leaf 2810003) (leaf 2891923))) (.fork (.fork (leaf 3121299) (leaf 3137683)) (.fork (leaf 3350675) (.fork (leaf 3514515) (leaf 3580051))))) (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 4169875)))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2465827))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2482211) (leaf 2531363)) (.fork (leaf 2547747) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (.fork (leaf 2727971) (leaf 2891811))))) (.fork (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (leaf 18322145326))) (.fork (.fork (leaf 19932758062) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 23690854446) (leaf 25569902638)))))) (.fork (.fork (.fork (.fork (leaf 30133305390) (leaf 33354530862)) (.fork (leaf 33891401774) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 22080290868) (.fork (leaf 23690903604) (leaf 25569951796))))) (.fork (.fork (.fork (leaf 30133354548) (leaf 33354580020)) (.fork (leaf 33891450932) (.fork (leaf 18322210870) (leaf 20201259062)))) (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 23690919990) (.fork (leaf 25569968182) (leaf 30133370934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354596406) (leaf 33891467318)) (.fork (leaf 18322292800) (leaf 19127599168))) (.fork (.fork (leaf 19932905536) (leaf 20201340992)) (.fork (leaf 20335558720) (.fork (leaf 20738211904) (leaf 21543518272))))) (.fork (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 22483042368) (.fork (leaf 22885695552) (leaf 23019913280)))) (.fork (.fork (leaf 23691001920) (leaf 25570050112)) (.fork (leaf 25704267840) (.fork (leaf 27449098304) (leaf 28925493312)))))) (.fork (.fork (.fork (.fork (leaf 29328146496) (leaf 30133452864)) (.fork (leaf 30670323776) (leaf 31475630144))) (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34159984704) (.fork (leaf 2236483) (leaf 2236611))))) (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2744387)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2891843) (leaf 3678275)) (.fork (leaf 3678403) (leaf 4071491))) (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 4169795) (.fork (leaf 18322358344) (leaf 19932971080))))) (.fork (.fork (.fork (leaf 20335624264) (leaf 21543583816)) (.fork (leaf 22080454728) (leaf 23691067464))) (.fork (.fork (leaf 27449163848) (leaf 28925558856)) (.fork (leaf 29328212040) (.fork (leaf 29462429768) (leaf 30133518408)))))) (.fork (.fork (.fork (.fork (leaf 33354743880) (leaf 33891614792)) (.fork (leaf 34160050248) (leaf 18322407502))) (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 30133567566) (leaf 33354793038))))) (.fork (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 27449262164) (leaf 30133616724)))) (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 30133633110) (.fork (leaf 18322751608) (leaf 19933364344))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20201799800) (leaf 20336017528)) (.fork (leaf 20738670712) (leaf 20872888440))) (.fork (.fork (leaf 21543977080) (leaf 22080847992)) (.fork (leaf 22349283448) (.fork (leaf 22483501176) (leaf 23691460728))))) (.fork (.fork (.fork (leaf 25704726648) (leaf 26241597560)) (.fork (leaf 27449557112) (.fork (leaf 28925952120) (leaf 29328605304)))) (.fork (.fork (leaf 29462823032) (leaf 30133911672)) (.fork (leaf 30670782584) (.fork (leaf 31476088952) (leaf 33355137144)))))) (.fork (.fork (.fork (.fork (leaf 34160443512) (leaf 17517478012)) (.fork (leaf 18322784380) (leaf 19933397116))) (.fork (.fork (leaf 20201832572) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 20872921212) (leaf 21544009852))))) (.fork (.fork (.fork (leaf 22080880764) (leaf 22349316220)) (.fork (leaf 23691493500) (.fork (leaf 27449589884) (leaf 28925984892)))) (.fork (.fork (leaf 29328638076) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [2436488464164506157716462047239,15659842670925289361162544214577166,26611551472501694385986224773140496,200727545178449032575217684647669960723,289787362923792259055307651535326547988,20771574467875787060727238515757081,93546855011608610636564788713815711512726850670627,16957689073156744644879307708469289,16957689073156744644879307440033835,43974660955555465882030788471492652,4714380351965818014967838674989,4476666847251496850742612987950,51428246148703092580123312787896765459609212057237108560400440,180786690887054981592196098807461843001,2795589178279578608743152335584827031729545696354209435709,43567507215594198805125342282715199,42512821916204311943080085215842368,180786690887057399296261342489443831874,32886730854116157514563312765433374896712696565841,36348583891762914624401709066096724,25151990491887668129870123727786070,329669314529127012267222960764056244311,334986226631124635566015799560618381400,31583474250073641029724,22068687851214777970012097658523745,43567269502090665129625028923592803,206045106198743160584691743550461382757,1355845137446244631239427649645437260959857,409779048710647008203374437238356823457420419662402333991821381769,180786691055414826934773596026428461196,3169205089899514502266808701069,334986226631124635566015735788138664078,145237708944,143085244561,110339657875,337644439194149424428049649083057311894,41216362200273177183272971102195865,337644682622678749505226878858565652636,271179793743935201530920368754601496733,147387617438,2951377208353343733151826251936,149531234465,129667010722,146314006691,139865002148,3347527697054309484932488564901,129667797159,146311647400,139864215721,142013272234,42918648374063510722972253082226862,3288099320137791868688260272303,3288099321908733349556975440048,2991094064391856910206391095474,3268289863133344097525284802739,28337441763843861024949,233962301564917945434128989302559871158,37930847710032401535160,303083537579696611855188474320744878265,21695965264607501914299,212692057929625910616795628322530791618,10750260574350600693509881534595928048521973958,6154882267793533346930356730734165266135311712500276596937,2206991148294064896001969964121238533673771585601999573194,162180745131974368052331511499049046223,3169281252668872079474821173456,220668398984603230484223859161219600595,289791906223162394432705172794662064340,196739374274607258476056057037340283093,36348613611995264012430942070116569,19229546761166655046053559698624743,200727545010068634460472869235045372145,24016036828635119678110564402598131,20528264717921630841987060077302136,229802647742670246202747918944192756351881078812548757881119800578467580088800,15421794641441647495971714734948405598008883739427296515772584312111038230242647609850,25962128087993308903481781278216701,1305106720881581766131657882425414110163928179090559487]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 471545170991717232685449953501706822683632116110949530005632041965888673626312162051903357926599701306437757781854668722830213178127596788360997045998815610602337916897057971102909186524198154664481469057284658692420605615229236592729465330294330973269325068531025793973633109703921304522316215668423900261240862391086248220044569311260114729389944468925317427561645511299816403138830262894543742186573031553704384572413883322865708559533881152658940480004498718529881002083253325987447615148230951981378377174048947100706167068367154196424139011681050363273580142957812200106113205385621083957682096099639972326926698354479151033824402701526451589369905334477664724999847113047178273448915448294823907940030918268827078099916583178259215113285708683452479629384423476015833752426357007387814738395377584536482559102306766490972987183215287718003196071559304117178276528384435916843801299722902146941072428143338270954946611290908687044700797297439015894700023598960537297094132757947291091297661051267681485462762099640617098245537520836940585305814343991583344172770584338893708682026307707913037785326143380078717747013736182930226969605453337588485929678993798343271893702412184693841145601984294795370274079338219662356099261959090788735667921831469435650389612441120608088674343826597175890495171477342846128680488971999293815283074984275079897997454072261836758802169165677312353295433939263685533368245015541357072972975216387705676688840520235231307146336335480143109382062719127908497991360917505702202894125136741431687215317754533033168986490886039368865876469448901068825718060415838142064313508928605103887026956260323534309698845572411968242320984009230450409382940043770598818231254628501772779934603363107997908548677926928442064100862223085243930199873478047361852202279811427076546325062670148219231876297447419584696001884749632661321379921667540318022244704612714261478347342164721240957144711435889641224530819046449730243924881351647167220133872309709041899052791960181941432178192860098881697595837781854096338658592855279296416897384368502682370009740124520878075051968599896885865285339704713215056948212719693056160087176560771298634776351395228054413714795851786883994406780738379559732202755183878056786819473133904860511893423953934796464908998437132193426074907165755832974972238905587374143113466421705486294799682389411492697953827289555542261393933511180323590040609501452566319406647136182885032917681205368082705531964110678367638516966496413438714324009572141020483087688245825550211444073522647414838243668702617249702180960740694336880399579034023145889618526771563219740052820571365372819107114914957008417326213805401503649697773065899836494275456992407157165989269444606620741165254736053399045133728619534533492370613021374434765937937046851086218676144241921134240585757311131241406451626059822275962838238214058262496205887409568770393454153122668102739767747132326665413327192319125304577326927065688084381361704098949422386517987431359506200718700332841257361345214216548049255286795235759939678292142754054782619731229289334389540637778629622808479509076164993764796356880623227891278535559582481248374214058829809422)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3169205088866370713557492830727,27748455931736395234254251935601169,26936109646286007343011323707789843,220668399459944399538034935507264639510,43162096766047774152942870219264535,24989711368122979023220606944547548,24990355211791360284353322327610078,751328401830199965595201289394025873053751355124290271,2852987183987613459930882397916924739916512,25152079700950013291950005302268641,43242750948432238402841872903017187,180786690857339584946068513693184037604,1807715528375983369304425462182405211591399,271179793743935201531046476141237637944,909405818912756490863807777863319556200370390938245172359066831847511099342299531836923450933712066286393,972118671693739089794076339747624293960517658155013224024358244563062040354963328419128936342877848572730,972118671693739089794076339747624073104634560856972026112170651698247561919476218966759171142102686995259,1043790503443428824531914492754766067295262624170727714886000483209598203474829903649567831461145513923390,297767842154862020708585894520412967745,212690516010896621932307325074059301700,25962722349988821341376621411570503,2911758290802637286683556647755,38182514112876467361919168337309704247721721522885746898370465753834333266497452092002009470585556707432294617933,4912455596463784758257670165327,233962301564954213651421275946368668497,4437082994599965164110731023186,2221506200552036980309000792616955120718675,38182514110632894597176113718330921622724239057354411683719020887939708636659052368411893335705208222952758285141,289791500822561956476607493682885170006,311059148824479106845913790120268010327,34887794776707811614253449079100249,4952060006904763897976056320858,22068687848796335998934887491474268,41657524977320113908159717963498964063937754141536,42594189297145527381072347183256418,35374632025900666463176820036080484,24015016763624158979734246875468647,212692057483966287548203083734434747241,4912455596463820795857493037930,1644360048722908113336188652890461175059307,329669314529129430118844100839923422061,152295809934277945148679371827043160694544638171619302576630215312298944779188454496780124099283358574,44542568424457712653901311507501936,113278777098418822272698911679437475072252835992436,206045106198739534249954757431967028086,2753282619418823563321563878263,41945152189828673927506035142103928,372204367044940739490769006057225261947,220668399459952862018772237913366631293,1807715528375983369304425462184607456072575,334986226591504507170974256626002563968,24016036850396227171037260188619650,2562387610757273662991292069462692512893515960902182660217914942995788421093719012647390073088606293502826663781530178435,2733473160643470340087429075844,999813279286761791826310117152228161210990778504024967,22068856289649153511788581906420617,180789044280418483373714350468254405517,291121134486348403863161126539186869134,150108559209494933224306869599925539329191468740726090140204444705888991779989078573556610922260304784,233962301564954213651421278145123488658,26611551472501694331934218119287699,220668398984582678007402633110841856918,220668398984575424452448907742681633687,26936099741556029352577140663915419,380176407275923842260080016913644009504578146004177822,180786690877146625427060612515202601887,180786690887057403723516010550748517280,149014933847103427262120640198819172168077749084638804363446064254697312172851036751128960293163602850,25962752096817538833002882751959973,42837340469862738669863241236419499,5268800961895575607762986800045,5189572799381311270169442849710,43486615319706200879726026239841200,152569216274875821639225934605432863365213784350480954131183436638100188904088376487183063246411240371,149835152868897056733760328533988280180085187621223759027105728232101044547550802722337777734547248054,150928778231288562695946579647547090862761772336670365245318613535306021047150490683949534323058774967,152569216274875821639225956317885306886776649409840274572637941490113485796550022626367169205826065336,151475590912484315677039705204326496204100064694393668354425056186908509296950334664755412617314538425,45110475893359959425771834543510460,45434994447018386152554990564086717,138791064510,138792375231,138790278080,138791850945,138791982018,138792113091,41944676733798531495709248820712388,41944914447302065171209562179834821,5120248157181329974775091893190,139867362247,139863430088,139865789385,42269195287456958222492404841288650,145238496203,145239020492,145236923341,145237840846,145237971919,145238889424,147921308484711921299934367372807917963838299309832877703778674099479038780789702650333097745237251025,147921308484711921299934389085260361485401164369192198145233178951492335673251348789517203704652075986,146311386067,146312631252,149014933847103427262120618486366728646514884025279483921991559402684015280389390611944854333748777941,44218049870799285927118155486925782,140937761751,140938351576,140939400153,140939924442,140940448731,42593713841115384949275560861864924,142010913757,142011306974,142012093407,142013141984,142013207521,42918232394773811676058716882441186,143087670243,143086883812,143085048805,143084655590,143086949351,143087014888,43242988661935772078342186262139881,144159970282,144158790635,144158397420,144159708141,144160101358,144160363503,147384472560,147385390065,147386438642,147386045427,147385914356,147387487221,44542429709882167712009928177751030,148458673143,148461097976,148459787257,148458869754,148460049403,151202184571886439186493120713484350011868053456172696358417330009093968279588766535168367510771831804,44867086978116139380684467528078333,44866710550035289767768710353130494,149531956223]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 173941149525848130887962207764942447169961696144763710410113313735537867982899441811071406434864771689749337024343546766253058978232626131422993535993173772884891910596753126474060627564066748992794628835406364211643253980222014878966061908623121544108033589646347679881691648318325481868931263981080768328978223578335317362230573684051997037920545922654738515653758158076699377496378417270392471330727345951686192410517800840775988245283767737459814297803729171994229862393429726986962076497082623529629867283726410888330514090106335449332920320324843020189788931545606186533126285319964397935360032935269927304053070660780644208011282343022057710246006631431805540845010561443723224237236458373157443243893401795526021504436917836856758936042211916108632787333743011347136237160475844559754251366019113294350344609737008381430411827781603670115265047762919512817587312917738263930278567218512181314132239761258913407235453769181919495659860687039687445119306592795355177661125938830959733621716731295770744965729508075776749244376069477510321556910819454024151244887896400149224221387179571510164780296895571971180644439891480466188377274050509777694724169044090225439692354470995037139438718521454291292935270627675035245174180011406227784668928882805804035386172052454992704639278275396135865479332476417526636044649180802210397164276955356209455391752061776653605473075230620943697320495079027996261063823295552165461671942235917483068131924958913606488835366621256773968812374585207655528759939184045221720881836149716871615776022608884709643651216474857392039436380590209248827418196374418409857202650915160708924414417816944851524230778882848793263023278252403348879491648706469743641591308407608927327442263451624226670353513002324768357324252627673489524990267172475218325239175458594486928841855194699773286332298626162633663840734367947233176924149912409117084622706976630032769480519421774790478281386398496896481313974329690744774451965759700877120827838413106501330462858845741151706812827063633988963362623875546215564459416110963909323596678879368569813829797709585972479663192245883987029156659056678736136828156678450031871989002566121702639688429087342860097239915903445302789868723970266284345714028066051896088392364914491939998376338250624815086214619308680093680375612108275898633594095920294396845202087251427231202814473299137672548652449180869438909453141287162020950820326624251870415602819335044501119375637567274853723272634312746847248006531446105265022796194264884719063296860318789183682890506377528733708420555026097982220215494586786863879893306661842689656089307907826463378451004903847812899309491356351248059509394977302894556072357134868810675049669836483979593637667044167549584397933585647284640872578461252835216306767973278990999527201018509241290084973598375224990578380386806461076190356746477183111003653206627274183677239080413867210826425052788971216919084007166996671519661378720600880070453326861903738124087978109191073069159775810073550035742427359177624579794804107555193014531896654794761730982264956882266120144872759645462746675188613080462855755124853745586465714392114878037188498893672723477303378658987017111320797919690576810087989506633257200276210204456251603863335169353950161632867461676832837951247598380577165644642306410906907697532583947901452374541210262758857135858954248911681021946252286045362430568845563867806650072758905630426198036407883087032139984744667828733928)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [149533398016,152295809934277945148679393539495604216107503230978623018084720164312241671650100635964230058698183681,150607008770,150605698051,150606615556,150605960197,150606550022,153389435296669451110865622940601971377221222887065908794843100615503921278788142458391880687794885639,153389435296669451110865644653054414898784087946425229236297605467517218171249788597575986647209710600,42269848960903835281478738002482185,42918886068220688735045050043634698,43243404621879115461828206064210955,43567923175537542188611362084787212,167493437809288859307717168816780907533,41864438482336106327835994766054414,42837994143311386508185462827783183,42270086674409139736314939791774736,127618544730145851462618919374583895057,43162037289307330768059620097659922,8762595218031459531729805416698899,8762595218031459531729811590747156,43567685481380364176538565123380245,120968510211652629891471774231115994134,164834008103592057617981470024741032983,127614650230198544068040666104337929240,167492788613715547790515867301322298393,164840336789901392364926563971716289562,44217990394058842542234905365320731,44867027501375695995801217406473244,40242836246231619887554211526120478,111011452503998595076148410383706000512740526237578756391487650372010632243933048319936944694056031263,118666830040739634984628459441848668696352253021105147521641333860853035180785860727573615227762218016,118666830040739634984628459441848641736405585870465352854626246841222361543641438187001134124151968801,26936753373896771997326899487872034,127415832939871682682118468353853279699124519648359900290030659474073809325098959299739926690495829027,36672854840490146402280107889759268,5031294213900534324130001359909,2931508511770125558515583161382,26936753365434291260024493385880615,2931520601028285667213412930600,3169281252668908119266956416041,3169281252668872081673844429866,4437086614293784211702045217835,4437086614293820249297304687660,3763492480381300689683561190445,4516285765982939033116906624050,4912455596463784758257938601011,3307908780684068547398021354548,3307908780684086572792720856117,4952064842608042356492755145782,2931567749578026538715247285303,2931509719957967308410813944888,3248480404358026903089242707001,3248480404358026903088705836090,2753243933792595895187973280827,216680227991626146631373964474400740412,3347527697054273456135469601853,5031297842006212819711761978430,3882421773157893877671758271551,4516285765982812925730270483520,4516266421989107470946063881282,3565412400770423373424914338884,3288099321908733349558586053701,3288099321908679299764377228358,4912455596463820795851050587207,4912437462133768681051288769608,4120135278462438794664872514633,4971874301383395579727426819146,4595504256057592763350442841164,3406956072347351475513652417613,3090043418600422826864724939854,4437086614293820240499064181839,4437086614293820249297305211984,4437086614293820249295157204049,3169281252668908119269104424018,3307908780684086572791647114323,3307908780684086572792722691156,2931567749578026538715785073750,2931567748397308810611199841368,3248461060364195340917863093338,3248480403177309174984658392155,3248480404357900795702069695580,4496476307207549781085215986781,4476666848432160529054062220382,41216362206317068411627154429088864,28559851265248772635984480359683169,36348613611995264012428742509991010,220665883688486002845391156710414390371,220668399459958907385740074008964404325,41216391921713714539212265485669478,26936277996459205673996728802874472,26936278003712760627722096963097705,36997502145959059064354061806736490,25962752096817538851015082238055531,26611551472501989515868194491077741,233962301564954213651403246153889748079,354244615838900883189965544579389297777,111284858844596471566694955068587760094172711342371569393647016442112326044200155936339252030101099635,26936753373896771997313699174061174,1227449572302004688762964611356766359047558982561833574490059580994823281790233645892436637778468816393337,354247131342993247830427383323773179003,36997412993724048735567014506140797,30830530399283615249872336041448575,372203474579307724337596985681841820801,3114405128403832712753000328021233302698056496500839650434,163707363415856724000925370810305104239307542402181,212690516020836410021178806148493481094,149835152877050174721402248603127832992186738818131749179883947256217385722602203982835644362133705863,27098388731365660535821866190967944,1937304864022783765156811261900865477808467485381319824523,233962301564954213651421260552936101004,233962301564954213651421258353375974541,30830530399283615249887734573470863,233962301564917945138872997732151694487,26936109651121710621469840138179738,26611383109028836191610010159289501,28559851265248772599960081387230367,334986226631124635565961729976810869920,5665069926916418109239340080740348069509665956,348927703855761219698350316338267919526,26286993318060046824709804441834664,204715715834672574343773432228915319977,4516285765982939033100798366890,24015403003335005581424214561461421,8141586134879372922817173994998779313848241154857617167538,4516285765982921018718397142198,334986226631124635566015755579347965111,60668581112232381681842144953609831217031139583101666813416633,3288099320875715681430851163322,43486476661956663344217073532376251,41216391921715633288841700593538237,38182514110633714916346754035990324216721365470776017075144203708828614900013061242280772770196999910666002339007,233962301564954213651331188558778078400,212690516010896621932289288684243522753,372204042546194121397460360335843202243,253903155390880391863926667978708063429,34239153854934227403866758027777223,180786690887019922300633359198328100043,1644360053834124851057981014944960557257936,269408099156990343750078204944663368059641247310124241,7405832655303098032860191661111268814701209764465127920850,36997412994933269576961826761184467,4660951429520617016256849637006992077693466564626397320565893452211013311641951224020101288811262332400407765,353595011675925481313622101479824364758,904041075565377917918433631717740013201130757940319447,2931567749430452586125570872537,2373973971095984761285114265297955621311706,285803329839493228493781202322612229340,36348613544294680244259755021210846,5467043063247482092334091998431,329669314608361220295993045049566205153,1742442458414731581779862038066639269795048,2931567749430542671314674816234,2931530272730134617810258924781,337644682622688423272516633379289797871,70713415545545460784008519118240854196401973908633625456547061,2931567750906282192812317611255,3248480404210543035688134415608,180786690857339584945564070951157765369,36348613611995263976402144514282747,22068687851214777970012093631698172,1742442458415276285070030045950112242636033,348928272010818129802198241841128772868,116932263533857540553692416912386727294233739728137,200727545010089187232423986059018802442,30830530399283615249898732911465741,30830530399283615051696364278158606,41964343434077515671559410883274785456876090745899158254309677809013167376,334986226591503298392206174830169167122,3049094187148236516265884678856758157972755,30830520495764334128664042811561237,200732819238771281090624943554426344729,334985983202585639082281626363433325850,40242806545342526317200218160272668,334985658654310537019091836544430642461,40242806545342526317202417183528223,204715715527663444600999124053932512545,38875111319332704680606532788704320713403996786970455017035030786642089254,253903156014802173877890101112394945831,397739251164516792961963307,2814859607507293618933214021940750292456748,271182714529760371142857923549102609710,271182714529760371142984030935738750256,4446986516095056019600655914291,26611551472501694385977413647635765,1030085803425866628615685379384,11683460271360928952060639893886267,24015403025094932410672598896252221,52093929536524157818177,225985959905795665316196373805097719107,233962301257902770029004739477327877445,234617179610039283159018800368784086346,334986226591506924726925142144591861067,354245183993966258135752028319805183309,196739779833637423912077283177338770766,334986226591504507170451836862151267663,26449272401930184010181749831210320,236968727547448260767086522290024252662352056466834517009813837141,28559851264039846780347651235779927,289791500574969112473386972039515608408,289791500574969112473386983034631886169,2814900155290158316873581431276759979201882,343615741612568149783125404800753407323,289791500535351403996074101564446774621,26611551483382321910427464744834398,19447594771213520080017836334055696103627986271,28559851264043978941085557385893218,40242836255903469112283620210808164,180786690877151461277913056608269047142,337644682622696886934710375181049501032,362234832558000212017263669949102101866,334986226591504509679803576414528869739,334986226631124635565997741180838483310,153389435296669451110865629275300986606697892731157925416956952791172107349448973857948734035765335408,36348583901434321181318742463747442,25962752096817538851017280993006965,200727545634048443732645679314963469687,353584951521513355536728045205090014585,36348613544293647100473241506715002,334986226591506925170187458264700818811,25962752096817538850997489246410109,3169205089899388377286107469183,27098557110553816461373319265326465,329668746621658110463587248389175547268,24016086405474498940258565040117126,372203474579310141894088338353777874312,24015403015424706445376282910922121,4437078158896686718790319641996,271180037271499730046202059479529035152,329669314529122173022133540928552867217,25962752021862366931282223063635348,212690516020836410021160769758677702037,26936109645077081469344695127152022,150928778231288562695946579648320261717939224656117475738738457478247894694839934853223676405342115224,13046170502201543743410023302569245081415803335084165371291,289791500624483086086589599843102627229,353584951580955029456525739244800513439,22068856289649154070303106226591139,24015095995414188626730668753360292,4152127990820226573958276153550868164364326363594021326639509989856678,353584951561122601090581810463697343912,25963197680277837977869680838186410,289792230989307687936742755783931467179,40242836246231619959664587495085484,4660951429520617016258343246035797192660203411156520457935250472653368227169846900357817404655414033181152686,3288119872614595078127415236019,350936555684355638941192705867319154101,40242836260739172552926703639762358,46408252841301951225325133558822395922845545076152,334986226631124637632339366196803278265,22554663466326436531393935880426938,27098557110553226165562959485932987,40891843652658051298895665718629822,3169280052597579692217973642689,26936099727048771907200412662764995,36348613611995264102518327780742596,24014927634358739277657348667315655,24014927634359919941346655232824776,180789044280397931634582743388680099274,24502874167286566609022247913330124,334985658654325046490110490913550374349,35537247862103076625400500556862929,25962752096817538760938691644265939,36348583891762914624417102766183895,180786690887050145888953636101090940377,2341309521597240974910751986740209737209307,334986226631124637632033121417578681821,351586159847331051444157930458828608990,4660951430614709638037663884989908292637403695583681079262140438282445436920608768908852258147744481959581153,30830520495764333570149508827223522,111011452504001579865506750583239874502102425868256590303442213364090958669719056742342154895998686692,34239153854932604072338688705664486,38182550829012299522627771935801096430962661585990751863373454485093650482682886084474919652922531660163646068199,212686864563100137711684613937781183976,354245183993957793293813470082250151402,36997502145959058920225662143010284,359053624936848659371365871,233962301564917944991317048532981880306,2703702151933648721566110946803,220660610242190476886619678899851105780,26611551472500956462171267321206261,162184233775764140360870569237741704695,334986226591504511303098972332470572536,337644682622688420911333418336500749817,233962301564954213651295159763369727482,233962301564954213651421278145392121339,180786690896960919757884150097689974268,40891804028902583452531050313160191]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 127619773382296448293926593865970573488922520858304677383103532728079420679873188407527770170390550115006068310701288824943838961221562537314977388138620895107557170458620823651150646175440621557107218256827047401300486736190694148271681761282835048056248763210633539176020840407137033418933369919467837145139331699844065686656310413417764331149357782870544706682924903957293260037101510159460050186768799727033193243942331223179357532911375605567547693732064315563396640007299322627067145665119843025352919879227837710076692674489140832352161024381671805671516502767333605810040251190294230517943891237953968031347377077697703003438255468248641400759302123570382458477899709160982128448752259680255357645390653186792656620764373658380176967867911894154680174026157877549906544755019648376484748651176108505082456513367345242489866750436878882218434080096997634235158972620039897148340676658457257779270660220891114496373114235057579932355460009529269347547903135366504050699701194807144544849728317504607476562634332433377187123429930771263733270464445479918067512010717449038609790416088480899833595195734888016790837688449245208628921364466195300011059752693509403002222123458432099454577047825043958757034012207864930406009747565139905637155064079845870859638973674407527809766866091440493535480522375172134876651029773587504782099783552534038541495073592130627760324199544534953395664691140872710115159971713086657059697739839261124098531399862552428316399531118699579796927612873812442906330497916741486832467427293396618677962817351531279394835556913083162160544698525252664749070270614759515124216346926173117005794411319238913989561877631566157677198401828175971517300550354248507690057998429537699146350472357856595217227060690619042587908939627957403436945582701510265194619024211679088409468601752829305146608635647014890878833764106471877391834972171600238700275502041675921832372370972990997836857537445267081725708971139011518802765355243132728995243218190814352659510004381108599917983135410732124170523957266488014170067278571347637809737489305932339874648190492411983087637861078895855935986168036245891889301881458893441204691692430062734454262612616041390123367757760973611366557749438621667974491953184549378481983816535194868944614936944656114442000099184956889029529669939016696273995128687346424039457044456184532603087117945375801415151177710947639166933064364409191847514048555155585572015172645281345872660944653208644698136250175792481934380801714815485950045188514114936810462389624792072650162844626187024530160255013169627521648225224418402798101503517901194169975700474062192746008824489686465896259723467045727658735102745945821859556255973688654018542735348897438362854638883625873982035926060763408838888843492634298494348821805377044672872972308638012497887412630603717826649549877094515010568367153050156835229935291407578926524660061999646826991665082048504242177774582990338125685264402881601400739805303017943962793155791056449407746144074047818430310656495045243359924668099971820728119428339007844683653186532367351850262206794013142331211851322309106562803626522831003480065330074635942589694691809013696438951716896302477895982795658814203484021901411529403653372798405701175237741777210298002396393445014359507327979083584429543026382377896363126032097776538415771028028153688581060240869347455555288214587918960534239926236400382436992043185990079675151547350037481479805486051903876358602119077527691771182425108416253852077701946811855221472734591763272474037284600896870644950039434047005806344359694062879104688334303833562180129104984638423401896267493833952099203049548746199273849335943776526286538347023854730965056294305797517331383021371922690727990372517679173645875263110988962685709255059731193041167647041482357805275902962710298646981577230461617331298622255404919041874567107598437696937625838733342632701692913276765647380791338895071640886165512492631870767390539255973675318534135185715519847143028347193571899064481196283019184290974583133410341013856500568901338046744183953295432046329563750634188313642655235239920341020289810438190451035323887685043573890758)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [22068687851210498055109441380161024,233962301555048275485498989095393695233,334986226591490000208748862462601467395,334986226591490000208748882253810767364,107457170076226200699043076171131922704804664838308447629901917880894908295601248070698103970310755845,180786690887019922300471196623978010118,26449272401929003310474641363015175,24015403025095965428340726094665225,4912455596463820795849171539467,233962301555048275485498986883753481740,36348613544294975410161736666748434,4437086614293820249295156975124,28559851261621995177147189905331734,289791500822568000662839593871653606935,13470597561009150968050791407281576255758308888,40242836246230734389795478748698137,334986226631124635566015729183552706074,289792230989302851790598324310127547932,3169243775968373949579543352865,5387822154583283352093532558882,3050580465614582504431130121764,334986226591506928859320080425771865638,6794624082069071378408971651600285636096213562630155426063444928632363,334986226631124636893911086512998192684,4912447133983083493446827644462,271182714549567412066698020513477563952,34888101777375073651259213396514353,27098557110554702031189645816436274,11062503686205093260427672151650747025093367347,271180036974392908297564157524103140916,33103021987555305858152680596969014,28559851227771334232054041977853495,180786691055414826935007816193742739009,5397724465529006885500142130761,271180037271470711399096520520044910155,82977532832238033386599436226377326676789889783662491325937486226700278751862547630510971637680257943858321659472,26936109651121710621469832621758042,367552069099320913967103495404497475316,27422946905149826026989546490664722,15553690544417930014907039593976230432022036089887683140872883236581275552379505608911532677240595,1426203646406363384273394833172,4179584210807202645549156243221,203386325559850936588259100740848555798,23853123972658047252902510973785879,36835133924361464179372770690438936,26936753379942138965160792841164571,4437086614293694133112160032544,3169281252668745956693143197473,2931508511770089520916028692258,4912451969686361943163406817059,4437082994599965161911707768612,25962752096817538851015081432749863,5239044458524485725745940961064,5159845313771883211573554452265,5229169955971864506967905408810,5110327712200468000577589483307,5159816296010221388152397010734,5318272621038750063339484911407,5278658539781617894542712936240,22068687852418981315028874801878833,40891843652658051298917663467378482,3248480405686318590380841637683,197398795817199366765743537970797975349,20445896999212123640973902074779446,20122111424548509810171699703584567,15577801776853504394489991856002872,4660951429520717152874359623533975121792359744697105404314414969940275603835383435456306187431200119513519929,180786690887050145741343654714395563834,14274088619335996136739946431877354068587583292,110356576607101796620902541725073395621210079106879,32886730854124797821054468377034102546341315057472,32887310717063413337113088666322112093838343509826,122047519106602082881585457265569086092315010897731,904032306555553959089378864881746533872071292051986244,7405832655301804404521746210157450099587636540951109179206,4745496987223230551831852147058632899585438912133537186386656543184711,41964343434077515671559410883274785456875522759202093493273469692433209160,48552154674371923908425,27422946905149825990960749471700811,26773830569670458164952863059580748,8762595218031459423623622881810253,8762981469831269181649889574098766,43162017529416284924488251405866831,41945072953197184699051416328705872,44542429766703452175378368107222866,5665069926916418109239340080740348067630389075,993845969037969559076463646693601009167681156938831700,46408252841297298927339886353267232598134563641173,13046170502201543743410023302569245081415803335084165142358,33103031826998123924542678257801047,25962752096817538832985289760184153,3169280043742926342063968491355,24989711405600417246976269611571038,200727545178449031542200016519935072095,167496845283880539923406475666903308130,233962301564954217783582002856862947174,27098557094836009810795287969994601,271180036964489387983281088936362645354,271180036964461581656322210144965105517,22554891214652225171886366141912942,180786690887057399443330880924664698735,2703749302401941072917420939121,2703710616775713404783830341491,334986226631124635565961692585094027125,291121134763639718960558638954847082359,364892720582675183632174754867801298808,40242806545342526425350395924060025,194749732257520169509332054056499884768281898358651,4714380351965818014954951186300,4595504256057592754539315238781,36672854840491326939714692990801790,36672854840489556052283616873846655,26936753379942138965162995085645696,44866235179851278362115325508884353,1053712003611705592288799963523620009300319538963027842,69453588584284628004396907386976518022723766404709340159018638745751878224160717479409139880183306115,568963797548903444367473540775852161616441524724473643764142095630219290703454947395134969201158726457220,36673023200336669751432079271696261,337644682622688423272246417401647568774,5568527966194828801232775959152815091761706928997187464291183636906589554284879016748734640624997880654561320378732484487,102285481864,12176773166748799625150492976980727700895405963,1481004571746467187767210688394810408146828,36348613616830967416990247798216589,3288119873500074831258585700239,26936278024267008336379222115620752,180781498273247526571234090485746472849,271179956122074826550266030353585805209,23853123972658047252902511779092378,343610791872621556206735088097146541984,233962301564954213651421284744609404833,1595404420867097256681728889255074673556724579534215077,2836646320513669412425570823782266377967526,107066489577455947733575308234805715739897082639289666769098665,334986226591506929302600382357087983530,26611551483382469574447648922146731,26611551472501989533882590584608684,334986226591489999765774803113902610349,334986226591506928859320078226748610478,41216362206317806281390102811154351,24015403003334267657609265698478000,1053716383477539874763052580695270873411886997142509489,33103358707245695955364507380619186,40891873363220765341770689896257460,40242766921588977184368063338158005,1481023850745019897055898432343699773167542,3169280052597579674625787303864,4660955911744632049457550490599756781488323736330701483776286367732859662614874891914484003537943549368702905,1486422505706690099261426303436771876247485,16588309264942060023911819682142754391596524963290958220773829150723630725747240413428025638623167,13732668690003615919140289511138450768788008045973467830209,2373971310124390039708249346692825772103621,289791906470760073696248072816679327686,40288013329350044784583,2201203119889089278141128716412232626234578266003478380215883047871810923319629769,44715231907040337172426,150108559209494933224306875934624554558668138584818106762318296881557177850649909973113464270230755276,16855307644432173784211197395413948405921863028585539817017209351701408191469820482180895899490254,190364379786527528689797573576860951731489330010063,180786691451559270858616935713276827603,1238648296012893709815751644893911267070608562971925770780019128218353095650334145845686316387613649508308,334986226591490000060922708293792307157,904032306555553959090758058844574930838964656335493078,33716416793450209187655479954517350527766016981905966401727738296921299000057470630251249874598914141830570542532827860277211,334985658654310536576153805993287620572,163707363415856723514137636802350731022374318544861,45600675622578395650017,36997254528935653899748888864331746,297767842154855974751142071091638736867,103857689066296004630471642159455290829407697806589199626082276,271180037053621070811828468729099589606,40891843652658051316932061976860647,18290423935186788906421172925011238714497447252146254590011032388254618573853717076977401578231784,289791500822561956476607513468725762025,40242806535670381890522439967315946,36749247195018736310252,117294695086869232311560892440361669062061644158963,26043871829302538359198280382486517,117293223019910732184381796217666808562199839217655,47371563053654512605176,3773350051625434138254670108666,311059554472671179879322269065293731835,350926332983410195683655685715863607293,2941454345225658593522458630143]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 68434474049251176888264479449641788836398207475604471893060613415561798236058372741046020404480529533841889462794708792662771449622250104009682025484897657621935011139931895569133789196240849677452321671362076932025264318255557586797527543930851924849747000871139219170454191593729007693498527991694178982037335124414508636853412479172071650472898564058142962346718180565850961966319169889076743562678690043511947163979525861341767771806160588929523208873433970469495407782590018222119282566513182134614760704306676555042169460562660107919330603871440211761966764864650709662751757854006388217439802769825994239342059719438213623677377774315266215541805015629872247042299882530209786219522752049780537595876974779169680167095996272863563386031918308358341591051014701791947326981706465956538830545010851049785515466625708288386764389092736625151704309697275128488000271059984257606579523817034131524514697476091835672016608665639025704941193574985235556793324784026148671630332796738056769347721919497751292169448090429874862073737028686600107436957425676554709225175399661902585095113368308944373767721475398400256089790395742185533010612507366667331920887321652226675993990844662438201327876529931987394320636606912384428139022165800431248690509887991220337048131791820107145575244037971331592827468247266058094627813035041050630434073665903550596777801746410492297635860188244970790348808237250299449864981299914020936589346282114667281837008904021466540881425635284533658531109081968259133336103615750732923111330622125143902422028783060916749060737655142240686038770951053885146853331492512816972886447411165285875680577021784565122375944619478047748374240257854144709642735168562476121569169094042922942412515271142728277820811824871340179014079005543862885477831770789865709577616676258747220367752057848113051282257729550740796774267752259763876978943627642471346908802444939470321944891821371371594440757741917906165278076062076982163986220695115108854466833476627547670709325698836602459796139071111513551287603578472347734717933516746988494057883565394306808285504417598618223036093192560627493945075030117556098918686548830266827503457193318020341632928574057547546744229981005313930928668088487487199117042996207809783508177764524111033463849677317649571692977908656492126940848847253392885993174119840837236807838831328718707695742063522117609746406359804927835608696330703374317531465723613014450273585874879707325095204216132835504402506954604518822665445449786975366749914249837614181118287358239057025367797602008999474441410255035933098046804155288514266885997750921069073828257302654891112324544437783516559330577049669497679628574216326575829762050406409006352235318250805454469204298539266661405718280117547307762050055025356941500109034587790519664222842197329998542623306044961959419728840843373190507671779920950724746150846033514494194867317241756779697047533793280733051461678822302852999028414134989544045599979644724575279992094684977739388265806881842304017095259858642113474024666632309323284416186949611668320380762575928964248501045940925599716774135264753378371024546382652426414923992409463232331081904745221660742296105092160639520461796625173810208688075637225801777364689739710194444286726643913478984499112201951247458153657010329040993941782920635430713401978940280253692650425380789053492334647494055951783427669144854609368645632424421543888951928358500684668069584557132535424298526936622048037951022624378361759425251272691408416538548900368401299152642302857042980592151128243140431512831376674892842259074000717521653277016145798761768151805572301326490064639864155535107762480676043148525004818239223394635743981187816747873291711593327507217290102978)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [370207522650437814187655836135850776576,227315350190595777524625569851164006407,14767376979867085314798589668497422,12359349148265862711576879661726096599133574075008847091729,304684876063257553715075090,253903155390880391863800549596955645971,223313554942628405423694080603723355087547111404341996512370145102219280445672465121777687,877118412492851883641872908759770636015395602715381948600855664668,835967140690066842693339587155652469989094301820772304196784429089,330042799611146500409759778,2703769857682865580741826779172,3496096222969965023273751255087,3307929332865723853856846682164,2416733410593332912086616512566,2248356640289046589891889731639,14318020388176185384215104365935133688061859896,28559851264043978941072362708146233,3288099322646693184499247093818,5665069926916174185466294130525975122100197435,1486422505706640579242003248976725815695420,10128658852556851217525905988519509996519437900354943485260458324768232446566159185727678179336827717336275005,1592550110132024382740481360176909799977499658362656831,181448059778648693757498328056246409280,234620424716309014562779574406723246145,14318200083846341834907335207573727594965735490,33103031856012343595320166729422915,11419359161535729140109969975728502133705283653,22636060504625674927611778955548742,426761587546799704031467593,204715715834671364975213941032007899210,19554283216454792505120934324541518,341258444614200913996833975057638725687079334980982863,26936109643867417779956117622102097,8762912169371864912962428359252051,4446975634582358083198315796565,26773830569671196034715811441645654,8032388858218151860399957738625112,43243335325048703648575686997055577,36541956938209240966662420811063165305217582471259,121319088017330268441941222807873188454673724577884,1005714842826402071917777810777195688044096604423562935050866642163816537623536275641084721856075540830305,128626952999588363535025632936630347485101756389476,26936278010966315509361283783071845,220660610242190475263288186011679856742,27098339224645602340967028900698216,1644360053834075383029894745736218262575210,220660366912704817580584099726724831340,26286993318060046824709805784012909,904041075565377933207963028057686032226135089380333678,233962301564917944991317063940373485680,271180037271510610378578591142101391473,233962302485982816232872464783331596402,196734181541972067974628985725641660531,24015393153007870083274670648596597,334986226591504507170974276417211865206,28559851265248772635991076624144504,30831689114788491990253233103575163,33103031856012343342865699922679933,3288099321908715335158465960065,26936109663210968817620531005495426,334986226631124637632339300220736903301,233962301555014424824607952337401550982,4912451969686253803995791792263,40891843652659379212262995627088008,126335341643391761837693623674159067889273723544584274153065401729487896410976701747665077,212690516020836410021160787351937489078,212686783750385253642010752775200610489,3169243775968500065764688533691,27098339224645602340964829340571839,290370052702612806724634219032682270482215879158372545,5122598870948824552263256196400397639399438817967044063767555192723652,204715715527662235232439632857025091781,41216391921714895130745019278203078,25962742157029449853411226125113543,3248459852176353591022632310985,3169243775968500050368572725452,2262670429158986352973094637095787475636993732196486614196697346761018157946005762176200382002454005214779747422870584658897351579855,333656836316633305817552518644018419920,289787362894078070596967764326000236753,2373975297808347677849115158994580443404499,13069936163378770895288750537315025535855667885306818959573,11525767355005677210438090379543291297981116554858795243735,24015403004543045903271312713062616,106868932620058592285278143606612802948402671092047824969373913,36664408769422142059245626057330433034787879573979320049734479836996540634,27423036036831769076487460338374876,380176407275727795746611374063621244163412610817038557,3763492480381030438511077398758,1077644083645279291796773005371168841321644857792534760,233962301564951795799818077683256170730,25962752060549764190503218990455020,290370052970161854091564477485846026588871671232436462,3248480404210452950499029424368,3050580465614672569824460445939,28559851264043978941098753941575925,233962301555014424086594065402703124726,10986149337857941375346642201291020353561091419497588070648,233962301564951795799691952692352555257,4721249388275378877424486536066196907202318060756125698148830642304699244678887746184889907937134601982354852927762438394,1017796326450663813898155357799849828476367701811501309,3666789717468731568519159015458832804502605575670756263333218981353726,33103358709663842742498945082857731,25962742157029449979516414812231940,3307929331389984325761059297543,334985658654321415137498723206645422345,118666830040741126954337688801775107883150026332985654223078638884374682935572117665492171724278569226,28559851265248772509883690526349581,26611551472500956498200073198606607,1247607274981604926657981554829316439428420640567346231150991532039163332878807903828770157050281903364368,36348613611995264102502930590767377,112498021908509621475820009055347863115289884623480265897679124,289791906777793382988576456890967005461,289791906708468739755433353964437281050,28559851227771629343926026264123677,2439309514528916592776542611725827188726046,40891804034950016671849786357061920,289791500535351403258168309819045746978,334986226591490000060616461312054794531,220665883688493256400344882080453663012,121319354978374359577964099074269142554329829447975,11240582930856155937518988563912735512285452591,125340695170569470148732243198085189974031806987036364437170469131022819239654710738786730,414715563142821218128732912690138731975422752727233506018122013113,11240887846457687734697834008475280749033331130,233962301257905187880734042928320616892,6794624082068899688023657005289550559126073423204715264618966134036931,56692575257635540179305965608851966231117169234090261392898245324832239024355177484119226497228381172072639761380336404460587639718871021262426281837615501327571455]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1163284223636152222135539475982083688126023715713714762946239077736498256261682443277020422962264116584385720389321110144535041114171323880548051507461859313079197321577572726406857237621563217099554749107440749304057138076975488186760310530677225370728707720507250247420061651924643923490984650124866345703371862375449845131045231398517307761203873894633577995409527033886459693200834550547521288753013211608709766642153181186752397480456162670997999657955759493905393307123701164607036924062540852542821355640918589413632149490257187481305881216148669887375312466248227930909409431515016992847716975511195079592686039780996550433158936367071366046546674762596356510133032171459403381184059498918666509917454207231304697822152512313190989633520898319886481286755583438480630711032706812920315672624685791802887269991608298688273590955108132437935450834434912763676341942353711712492086172134662635605992092296545211608884356098787655521350174504471449897211157184459650132444692683648322390915129207555397421663278011733060679427780171995092338569140311176073900878983835037238761088418689813350032256990838810168081799792558434914602001983755783811647333014504190599538302978681840116029306418157967501889054527518140838291328674521326591446360299152327577538737362041409018278365462521847302257487539543773974615743130637591543972390158325471340409615671811487869673314125383986135476421387529094463482747866127216884365047564296035974624058682325805535984026278157424641571257278270726726549017692466606415828848832194396259170949118901600448862534079814527009817497313458271460395190666953620599256188788720321105550368528126824238175009583301282616000513902192601910724079332673903915992321366918346293609398647228089881287683763066038052174144554524237671209088072431976597862514975975906217542657396928509779322621747249006595394911923473661848179014948557577063332601596622464056306177931014239611835178667122603934642204620194036679883639327004814897216639542037723684725029111974340806750362876525584490482322541556729676255287564139156584042804809504902233952342789154094358940276826368012221500362400758798299163031228441940822838865980695544343355976756442816111704226625535339450903887829460986117999046019152058960179337937050693408036154344636573190997063022232768514416413393019211177729744433178023479765325392535387491524935288463347659914730835030024899700900374719190096074062635935501740215869210143554318548405765576190471596200570751456224461889381845860311634292980252057660305284782117500361008643406311224466034194788610531404667141433887896007148652066947877062456767218363383154708613696868669676533627470802044752887889542946665432802940853437026688198738238847587829830211050615976280683782793350178143988538407890550580307347460902093970007847543387568300990490008575628002165036199025595965178944526188669018800108436435622149873458181532676280661277863087180294926667891054894018900228539117492392737540974980260700351452696981097354187587966522934529789419472902185872548604492972521327098041071140654786085740876203779982133751676870564674034356364687853778367415917199642824541077340544899067761599907540657445603142504737082479185520872959664579811719766180402447776819966910539578947775839547345635235883928091431678860272871088631980107122317300525815212829566238158121524569956262705221406389045195175135876795887074489243453567207890358)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [329669314529122172874451501947819563651,8478225339785949216873871598072200793501074070643538846038442180008938374631945706936289080744787,180786691055414826935007816193742936917,180786690857339584946068480707029900118,36348613544294089822331009730648920,579284300198148260720368032480215871863141414602268146634802174812,26936258217225494326579274665302878,18190299541882803397863394512529271323484749484671676403776262721236828026389983787846126503304031,2814902813746090523622507485805807757532003,41945241321511058780127383565474660,334986226631124635123293915403310078822,5498034082870729651217310879920463412556689981570747863338497086554291211975838638984351825191654860245701510107129551720,180786690887019920381739585985157634921,197402041002726274903511489084448152459,3268310416200443119517873314768,2201203119889089278141128716412232626234572819489899491576192213748618692015528925,180786690857339584503274565343962733534,252563623901301425182015849711947095021,18032255958131971546730804349790457699052442328235433836031806550599525716556240755709,993848156651875998655315639362541355027872589535091711]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1674077718064998219148327645602491509419073844800194936015104076834005977027422763736426289206894021711526241156679154256673758874579908942723012240772437020031226452191719964155488988165435495001856729145280672081158132211985885170338545426018645233699233753209145421173239295406588036375735982532481764783431653502192967360383584095489812474974340595322627419922793692649871282196599959363025463142494938453711333809792051278355926659759395604358142266528568986468738663962043616991960982280326973260577230357316024101426796955099632207184975998151340399357687125159931905835586983153850911160842488442110424857552488677604414162613107238755614038615433886012298085803647473282652586670042687220151546764744336294295233503550003561689241170160207573224936107425427790359278871794112824874984823850502637050478054552334967463424031835558320372609018222962724655788468710743140450336119981291907541578295445617693654561210741813371820574499750941067326417672899737136056755263248658614099467691925728503559369254612818655530362849316851676542406774290522825284600034526056091519230136300045307634025677327337217638236824915628577482046081514159562462566379608796624279159104702272912072136204796113071887925417955412916517970559421548488767908563065386721218185643432980019746810456690004313702713059203715685646448460207361495987835334573418722535120707551195975221841738643851354605537681524308938330921933199041471568616450851453920315097154895897918864783040779669516750284708466407310199629921225767193129129902021385920515775215770977873663019924224013533639431396920595690996851390334529488742518178590099238187709074849759824778132657898633242091469139335924051356169806709233832426753646895844964642223262660890315421146019514900528492943219767417953117985076386768622493999552900175862819966376089045535871465238675978711375991472863005915964824491731735034616234113850314426689715433333045316964375005947478832598102673203078867880387629014017698660964287202136805215741387529086480363761546399899787288273272219355423050923477749982439302268678267226343058240386043195212070692266773416716083533756851895424630198306803158897789934881443697938447786626286204590487045476799328157797286706391915130676664652655820175594835684984482236207041990555267571323642165742636872530777583026167337727123330697480629954944587172602388169130841842597904837705767215504525375641054973045475557212692761128451325337708680678176258827767512268164733702484740990723925447700717337146214114569303553492821575181323009008416818510585869312127789528816492962199634677900789483964220481084692902531936306368092075915347993276551953982340966263906434107799877093836996926879574356015864442974156473954048832776066252240197619598428504246876028184732784728974532855938744317079179546267243510542023064038678843996585470674362440)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [26936278010965872715445920715906062,981874072889762926394597982226758839953184635821857807,28559851227770596326262297649486865,40242766921589124326005875112582163,2744207168399913752238682650976444156222484,28559851261621995051022207056124950,30831689114788491792050864470268955,5084272384489697598880417173884097565804153910444615730093806182342855544863249424311782314594414404486918900087536065570,8386827364323367802919583376856981541105163936789820447779,70273907754914997984710537405506567964161855500502030184220570058461808753389280861731727340193553444,24989711405599531839307121832533030,3288098111949878052395382512681,8141604117560938647612656664960098464539896412902682369067,289791906470745565996116862691509181486,3248480405686282557185776163887,334986226631124635565997719190605929520,1022711928802354380022233970708113936403514473699795856649543558147019803051640561812793039921,124842764746381149905057857752455314502382137902807111407414955409971539290609953231969330,1022711928802354380022233970708113936403514473699795856644226402735347187705389233520360135731,124842764746381149905057857752455314502380310936448562005478685192037843551299425479531572,1022711928802354380022233970708113936403514473699795856648879349827034815532792663467836415030,124842764746381149905057857752455314502380310936448573968692965956650240934468731252350009,124842764746381149905057857752455314502382137902807111407333905006974035060829033580305467,1022711928802354380022233970708113936403499507191386625394728325525077390559548805768462572604,1022711928802354380022233970708113936403514473699795856648878944149127345115188658282652867645,1022711928802354380022233970708113936403514473699795856660841996111191588266470827003723488318,676471545173438046471377141773086389196217878708292711302470370152263344844405272576740784364634184457279,1022711928802354380022233970708113936403514473699795856655525733165159241628471314455927561280,124842764746381149905057857752455314502380310936448562005478665380159445509288469047909442,1022711928802354380022233970708113936403514473699795856660842564018660490218094792350627896387,87498407047441225861981231225392895483493794826297046184688546327192785405477473102453827226275257412,676471545173438046471377141773086389196217878708292711302470370076040094654115056760944872299918105091141,1022711928802354380022233970708113936403514473699795856658184108056806055856284526289505852486,1022711928802354380022233970708113936403511480544442602960367077000482400104016306462945025095,1022711928802354380022233970708113936403514473699795856649543477017381388444958866023787895880,26936278010965872715395334322429001,1916619174420104952083103929555010114067530,26936109651122743585088175274859595,124842764746381149905057857752455314502380310936448573969504262338377865762343808720280653,40242806545342526425341584798555214,10129093363857152874029954471830588983121241276645216286017651449258241787567247266658515051007696846226299985,69453588567981377486056334295624169738186400663796399964628777707314002431696415202028741347057441882,334986226631124633057204518359857372251,1022711928802354380022233970708113936403514475161386805865555556635468060023810736982572768348,252563623901301425181817647341434739806,36348544277681657438183116206021728,10055266896298022410346203364097094376886279648068127143473520847248399744913669113861890469965948501522226273,536890516939985412161899077102841769764862841343041077915942535067624719543896709292427876919438742396854254304336994,8478221260740521350192304423493136560538190626838859705337582215883243420386533847101892307557475,4437082994599965177304870329445,69429178588431396621236502971362391515955538173037,74556796699004270321168920005789634067345088303875316778000044825983008485984910709263471315052384543151094865006,8378056120748887081142140688054355922972389258725813162895545745408557672373450527561742102404428,42837360299877385333459056964803917,575683852328296263029077738898548800677763654321622867185774997517505449041216085306609459551550757248336,95714720121312656678901772282172546387,36348583901434321289405133520411989,11330123517623202208156931598945993977303735676,8478221260739914243885264851308348901250690365704763211638542147076837453554071170986360516484478,289791906470760074139114065559625014656,334986307721145343909444280301251206529,8478221260739914243885265513902972951964352903699565490570227113302094549641928799994106861428183,8478221260739914243903359352981602191287533057580298533361187419019023544487312638699994257399279,2562387610757402098912967160864852537971763439166873233238250577364719393236037569761575883516392137291956602340582202879]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 88220479119164626174871771282998013720341561328800893756466056716240255766136430413451995979438547702979740388672955666744236987364085618597850610580449216166130560752296620422525160761875001275179684117373618540345155495848042307445796291081136735728232683942106316031259930988495200331697180852733756547088190026088039585678814178867092638585194520406616529886303470092949253332974641543488668541005583688488663172064705765943288531950662495907621144045457933281263449104383209803813683562891682687516221627050821503684365846887762947532648165743002379059174376989163783442672773981688810452398468466413560796216294070672239103003834305031711016757437596840011877968910874283645748929313917904620661401898209616483689245426382298426836748012932007562498443077509893233117649525139456350872787499184211705021390633908229962395074427428600801740314833102210673510773477152521496160692714575906168040571557037433379775096125465478899411755997902066492434190069758794941517376962365480353803700842713753987040729962144552237413062942166812617322366744326561681055032916671710692679798612255943771863254607814946071299886083986971533993878852711389242874873893148752714928574250020839141438818510606021589901715400767491761638205209097373337843680698014912347027869331440321847225546218731765501133390094554214455675966593820703302981464692768737290895235190681273890392534243172574177770700261652392086638510214306544704996801948387444020354088176911800212129230050481547190330372284469544198061835767697051459029535026125901417559262533117939560048287785386557053153765612956440794399530170945962707945981505619807887096322342414991723267425232624853372164337704219221495522217599855536490643937176641415875161540484261593089284402444716393016628181418588146540012658095227043667543217138766913902201063176640375441881634247342971186833795179936313501707571193795496471156457854185128699514855385024254495610795422767479935599493227189804684593240191194135251402168850272125536884027032033234973847755326116924379840625338885370147700350720145818068071905196145107761946881118972746086421464500462613662346369109177545456978819051713805795581482766913414882593768922958302996793190261513030043694055221638607417043115031753254106653712117157218494241169339687097233273267094908433974861629073456117934088589314372826840686441616323336539576867898336741558914499446299923838789535227892756086905226713238405715963969133453789123663588966215943413815167276263040020002364584279111851043119168458724723364484317143770023020082464092142022597535652913852326530892578867793980319597152222245680062038409429156462604512001318918954094374090889309988139765696608746929261503872367046672845320577459789403473346974320625139786657719243516043885667645036909826002000684894567347821738729754319975036002168131343910881252288355896408194838544441714058205893611886019206593799301940315192822525541464342174555884518719234556617193204320085003060228947594977120441438989226253644751242752147666438445312100608789424712458157)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [40891873363220765035453339414568453,101247788698507841154367541994595316036013583491739690013040267,1034939118742665312974275494544476184234703413782319727983220476670690623212039712948961255053,980516218044207988565208047246,40242836246231619959596417774165647,656357158089305562771776410016914311451138726693959348662720868860494381300310223844128279940321113118662194815409811,625545030881890912175553662758258033403033032172034447324368151939327284581299787491001845524637212252547547222089364,609280023460930726649110208404278761643286620903300526913026778399420907027421184552567850334361550429860,4529339454019495413174277038542583251254445692849582330261045839961741418906773171639810900878845941529048870625405411008,2444758685671766994305384023985610399948483,568963797815975165607594656394118214486082538463799625711052152638542469264857898344753345871685663956676,40891873363220617479515155763830469,1022711928802354380022233970708113936403514473699795856649544126054488703970084727242864303825,1069691426925276478632840240850,4991221952191944512709510827247851615381803998439837916471515368781882319631301072286741029939696834325880531,74375002863883145342908960986850434770909011340734927601687839160085559939870750805375949506892373716,609280023460930726649110208404278761643286620903300526913026778415757119095617806675627567131308232646357,609280023460930726649110208404278761643286620903300526913026778410312601387181693051016445504438101188310,609280023460930726649110208404278761643286620903300526913026778410312601387181693051754369323778835586775,40888090232356409448116312696814400433207738355219152211734653901061179978755831182585865555948310336557050601176,40888090232356409448116312696814400433207738355219152211734653901061179978755831182536344326713920508541465108185,40888090232356409448116312696814400433207738355219152211734653901061179978755831182585865555948310340956170854106,40888090232356409448116312696814400433207738355219152211734653901061269339628973108997349002955396748352562503387,4991221952191944512709510827247851615381803998439837916471515368737280831228406427372429729952299754155253468,40888090232356409448116312696814400433207738355219152211734653900695804705537381774013799990247260524359389912797,40888090232356409448116312696814400433207738355219152211734653901061180114870107503564721198426331279273104613086,40888090232356409448116312696814400433207738355219152211734653900695804569423105453034944347769239581643067465439,609280023460930726649110208404278761643286620903300526913026778399404291677473879149228480772210098806496,5890273409660052545260954621716959101003971170256402233236038698412777771385535943576184470779811753304891105,25962742157029449907472015451135714,289791906470745566143690815281185595107,40891873363218994148022263297613540,40888090232356409448116312696814400433207738355219152211734653901061179978755831182585865555948310336556782165733,609280023460930726649110208404278761643286620903300526913026778399404291677473879149228480772211709419238,40891843652655542505694842486267625,289791419692917496797961727574533381866,35537247895951966520913191889477355,993848158881901505218739533760214541955515054213406444,1005714842826402074404576177323040836401194609635115082207914712091439785286588829739255155286395303599855,394060950054177148532238517314132952451230600443023172387649589992171155492182665975528643333993497165380658711863024,82577092916679449032150530001597459618678940272008387610164840096508086820170407581881853693747371761,4460688102808745235149595802857950492928089842,5255834878737843451809785990794472471761918263236976488301983442311159610840087622374018305430166868444586565216952753907,27601830650279501940923646063053142903667809192955768890910077903751457102312533866539710776448682842172291865538723001245428,24957606775118507545115984830955506876080795667423320852575088602383251391064232031875687761929622297886549004634453050498805,41657524977319447509379147341180510025884494831350,80118145535010519686782196585583486138491139652183727332029242289169824222940176118486328614292048167205777546999,620638718809777538925832174546398628638201475915852031282878027883741005506050768240259808314352465060901440064691960,1406954022827841456352224805085009392392900396649684730,11539956791536003961258841084281499368939450443200202573861452497915823432735213621316498001463850919001287085618821691189722419361324795,150928778239441680865817460792879002305362594663649684087161871025170470612494691646626383684266204924,28559851264043978941089954895535869,1676351158135453029134208657396451941024630504339283710,2902226445225260071806911872187109113700097,1921986594145951935965295767297415696195335,40891873363220765341768491141439248,36429673882246341224712476596772627,3288119874385482509203531800340,122767925149707284169650590856329480732637921841939128292929736472178929494741582536890711215307857691,2743953286622934681181952684951990831913679197027985775980828017671349055010908976485183330044478170799468634173123698462,4529339454470452291765856830218452500928340184407154855336215220045412532906325349463259473700217751624972979051924922177,8238815992433885773150434429297058661677218658133322456888776038808976318350456213060447971703422359521304497,8238815992433885773150434429297058661677218658133322456888773846467273785058990534843732712238548163267502042,60405071677475723322885076869812577257787288251218234881871635939437543191836445495281115730191424422597124547070289334690186471023463005780170466322282651261706239]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1967732028051151856265246574960826997797149864543055466225080484824719972482026103767409970956656533261389456105549263144349619002248087750501965501136797942183464180189731212369606764122657524790570929961395538137221504085179859584468483857414826856089396990134619206116809451894590738867630076104159094940508943900353877292321079574822929410078848013154191754309489366070586197163516872120740128426179359475456872133619974459680414284294328042429469826627618677518377194302410477534835959871320854092633086985417419825480043994857488412003800809024948686854896424818508385457595966225372882421679536307574994907625686422334411431487253304154948984435889043086967541244436108337810084559414053507762815040414206239859064748727588546944588433298044498135297377748462141301214070676329901664203803995150701987651345638322151839143678371149406675513707445545759618940471929264084491609294821679904522215763274913386999970204961109746371020861937931947932019035964771388523164763354104346963358582663605176424011467486227641737543450998810663779009039768847429072311950946434109175564892968099050859355454916703387305175281600824220918650999438117187804485600681465026673754112933876816819788357239402099857611187210610806696493752424026828237913397786101038407545728935822674374316152362114157900064774822232357000290956186480875052282020009298634750605490459436041864991311285708731026023491331708940078485637831303070988146312385028185061797688220864214768583193764004988259382799070571337552677931336608439213335052866496155098985533448247017979930671375398599714592656347074527993529145422588205830436568872261263264873295829581757350503790246305841170448895593697625601798681497175394768971571917867874068616499052856790956265212373153356738988078068903740827050596926884311687164285150522637651443618092785053183910505900848118776358805296666914307398597996160952442384629941370286974537743610055738382150915591440477157319055362551588881428449862257605416912923778784669993394600392330926780638368748799485727778566414145396019250284268679971026998393975670104679070663835929974825566217364117426916069776851339534745412021719371459375308356507561870223334408594436903921104480878872009784203534672675750815941977120222704239135691246067118346984034051561742394811998663524636079888886138836769725051519152467535582866192975980636562394995192456470873787131398431196694059825293421721568772265848799035900588371939183853201527409791742745719945654516662944293427790710174739224818098539394103017441783398166407691150154709362378825553945037539265843994280181389221576006552331740039808540308307202414398973033501498840252727158036108035292709486973734770720491788991849068265233524276054217356312012419183322418579922756412413804892245840289913467365336724930917598965518322900516517860517427473599906521073378231031472703036862878865649848172940082175045819996205839827424339647809266177659732125545652505622881437891933989734771444273279395372307927948130400155714128492789271687625186393473230123938872573427519256461671160754501113)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1022711928802354380022233970708113936403514473699795856660842564097893489173507351409252737079,312791155594304672538598146922442043573116823774597214004002904800600843126608919196964723360076909861120989947076843,122767925149707284169650590856329480732637921841939128292929736472177631380912867572851409794453578019,1486422505706709907511571975740275187360038,40888090232356409448116312697178665680030551824154968919985021625628723085675874116948934974158176335056255164711,200601448510939503163800212668534229483869446775082,1005714842826402074404576177302230027547664806418784765247847994654369936866983652757647660523606163694006,1005714842826434671456106656789403327610590162234601588099246966104728958729924057759429081787791310954936,8238815992434152828572902127287838178714916780497620886103677875505409353889150480749764376487654986220675572,312791155594304672538564698790715438366792147156689947597823031243776441243248558387391409138023471755614642556215798,938649679288597681946021481705169233581258392740941691344381178201327476160082249289143859615129383867354817155758702471423917117414633064625535968411230719]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 12744577580661724145864987750303028591712784288434405350923735734761001084814290940059366464660585674456058663222733678024315952833656378643001167549755696884317389864333895908203616178657382674656123510821498632188212404266443372507845538325149125717799605725748532210625349310979817865596075444943316487435446269249148542936995436437797003038257721200837606009796341587066715184271584288519643188721015714681565333579162831059608033063769029539784897033704835182982673173957843981154962754135921680696299741316009086360323431229864610918877571710281601110773251581965324079682195059572977684502517750389565347047178112878232094912460737569841671130849112850204234778813621894852930851518459316247320532569264084912985552433836995651869937871276541093801395098634361757475077681255028860695940904915406106421465394443367313729230768606480611156371149226650925778453804458351823497191864977102626448218599276664967582754470792423672801258404307199830838297478298621474906601077232379771535961043069249396208978234100472484183668699174834789716348523117878554857934408084594251291404054769629270682674452576693744529219462886537174112066294882509944359011908984560018619845574248325074639437689994850660243104935216664872763791616554606950900714015349845537979133009488293197029315881895626316899046488172194574490776038709209072326323138392934192481309237627224082885516397543693075536453400474493476727796776690438495643357295454959327100692202083992111755106020688728145866448700694910754135617405323935001170006992242177992384632394197777382989672209232616824515761671696368427930269399951501370714475429557157001798652301022036753739594958926169108301670616430921864125985405980649503567271385982200635788502646058943445542357866650885839569472293894673065292268231885581362812296048921914074554768233140508605460121130886110555820598333835348673760168596261203023696524751943350043486133949914444999901812277617492257303664882752435865324713561552696584735578771230769444412196146506336860125832305429980623454579979605699953936214787803087606771135650908576744525237987389063113991850855681946306238628203357090624815446386377196460871983119199626788254439383809943318865408869597562411679792582419453194465217878315313277476531356106512187569390446230239003209784035134665588497929307140422346198877016628868005052217863366739106411454869480129877245576963628231767293548444988398184338987340103843984231049363466101777169727796813912933852325020350192619455160944914098443160928240043795586976125880811180421462324097283513537372778880067280844060186757752933969871421958106769947584295219985581933932753134108505503944911332676538130214402334706069889178461032882367321945952486248115818358146649407781262562154176052466684781740649580155890474436784240855740342518734671800)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [139213606577682076026877718164925830325994923631128,568963797815975165607594656423066236795411587319692371963224129601859965431268039354617741873663946367516,1829384642090011897230901908305701724877176955331075977647423950238577997351442675594212516595,4991221952191944512709510827247851615381803998439837916471515368737280831228406427366384658024260456083989263,70273907754918977420541716171930456421449019077731955359390451976392587210992034560741598621828490140,30830530399283614961624373072929715,395289557208411133811541120737429099134964656179126349640656935169940279975640332874891334012998264549504642340463573,10714344916159557297325505020501204300988424573358868868993613784709991502742475222241206765462509,10714344916159557297325508112726210475982595815531529828260699169798879970575524743418111171077102,26936278010966315509361283783238639,625545331550389953499452904498855238809972904218708512227023858961499008336181834709686200790801513384070353145406448,82973973315664321578177010310100253058922393508871953925908413208401585821641746986202388956691771341506166760433,121319355060043456867103959883122723962839407633394,38483182627596004222757494514291901024249663056540342255956644072730087880018920922838883880392015526200573273075,568964344695389652982585849031378952691535969153467987747438987566581253825863023999244670609562223617012,38483182627598191940741679266975777817326939819128439051930215175513834122807422330489967949466756206316197356533,4697654129345215359223326967024766884897136682575061821858106966062002702781455658384998584054474280592843766,38483182627598191940741679266975762996844143139821957611590782383842003184353056883698087805454265568497424770039,38182550829014213366999732864019587672725662965751300647520380906853473161592434098044565349368719812824735523832,4697654129345215359223326967009940974125243254146326482178815488794453184307663536055216338503258142264108025,568963797815958862357076315836406382750167366468899588357052697268592144744960635719961203723695443518458,38483182627598191940741679266975814878032722368765987443138961096210532340473967191201544027243224066960880935931,4660955911744632037233343275265065428362696090675534125565967431493880459334280118027271308228475561940460540,4697654129345215359223326967076648073365762445402907870279197905196660788853166776847747674409245183001601021,568964344695389652982585849030474326994369436376721339427058613286477582070662707092686408234500402291710,38182514128554680323515753916964988329480815932167042857459699229109450066739878510509662008664333656805917959167]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1030066943291804562948588666205458279738686711284222642117754499307802141077194193005504290432419053404014095112219098763625443226613801482820498828353133161592377555163484115919278426632930749839123146163072015665735151116245414955840957260080752313941946340108924029646030575783750020011403367751366202362073761537890621212006456472543519425811632508771863334770096600545731459908792317035973988958763986800208604827267554092216247716957323826408628158633350648748193772745848288554124110547042677164915386319161997669810166743386020359473579462331255323967598517822934941443877537335221031439488663018579505990647133871104093184170550445466569276997023063144629391512942053371594885400909494316651656625178020240254437603548197487834610837701069318305632381413712764717839291268193455842729792978939631150470509743349572310054484834912825496074653491184281879519104779103616295307245435170905917798148130596612736308091391019699424247221757302370807878215859517597400218723754406489724710169668860639953613346575952606967012384079378875416962170107956166974159276802434335192871280924562383930065688356991225683745848934780343322358880857826996271075615154162456696082868164468017913408399032978454784629844036455487835617039837275071546213380469276404467608121833015346339511933834230675410832655176352726192110137182901952310379097449019243072830533006941318813973775337151704744969312653380242938308914750711722384044914754201777305321400637448056603619468569815816770582227057207638149505488942007521870851365588723339544966499155045634728464658259589040798395743403115136113271635244835061089057662409661455591366317987942631845303908845350530053348865969950719015779237713293215068419857337752325163067495028004020306818397417144144831751118004959763544416108141819801798738717430397162079688917417131421997639750814843858596511536818700826451894817474115847170472214981077682032019236347887058701406936829383981105784593676086663398469582958728865483542014239998842260144636652694294447590224542390371915967027103085631909904681673179149476818584473053630968131544818588340317670148314822650299800012277127277002370659839125464977406037565750535450991553979105201155126700759464600422621640638270767372110308037139901007745074821718503451033262743456920516813265029482053132428343268879254188043813377640297611585995982137219833632406323354393964298320900255814701870105720680645096648538370761080133420122132310670314786984013473949531540618501515135673538288699136330402679392993810536992380097242794212074494614573051176305015428060148591233442084292354475866561017389091326417852654428462880057604413665161738602075969965725951206150827559713660824913606274148418606858187637770683069726464556418030545996771542073609025067332343569312468286764177868002644969402448401045871173106824386860283928470133930727721753775141601279734477720777055412422327402341583378082275265749)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [38483182627598191940741679266975814871700121457477507371392066276024721449306187090670777482451901113579503461376,4697654129345215359223326967032173055258767523747651385340791566579650491917456068634158383774055807739601921,74556796699004270321144473087275194405631115066520350215509872909062895874613254125496400455678693060227276841989,679722789401933321092136957481394060329396923019101757167111410126760852121956966088798654860280760724028783306318865,1034939118742665312974275494544476184234703413782319727983220476670690623212039712948155950116,1131140548388371336887560079614138383767084234083882825697471358069321116860862924945569556990026385040457,9101171472046152681887956701204631575579475331006020787877635012942171368628942968833098485315288670742357066,620619780107341602273885283555994721107009235904292609782297184465355029142125519734203652140841879380646172484019275,1022711928802354380022233970708113936403514473699795856660841914981553173364641226035902391375,334986226591489999765774822905111913624,40242836255903469112285819234067632,82973973315663500891895827374346475643142657202070088199602688115079987809545506822781320080649297567849960809653,289791906777763158809924283651164087487,75909557226680631228685452676354250199592181989363043012977535374563207896617197047002526409546478189389912581313,43567457720965612307584063237170371,69453588567981377486026684283773839459895752518447612817224099761865556844767061594423715091299017927,568963797682459672612019583892449234938626504472612268896441061520748892794804212737280082778552554071240,5120268714971372010766963156169,334985658634514376574805911455626175819,2562385146628598930376450988341396180068188605816068865557158900798221447503764113097706444145380021620786345457796359500,38182514110632894596992761082851005660008917480864623685046120488904565127213165826486566480827519555025730905426,568963797815975166603091069125020293808244730067411594878054909097618156462935442618194522168508901598547,38182514110632894596992761082851005660008806998998241974176189811389521135987157299232827324069415459687778854228,38182514110632894596992761082851005660008806998998241974176189811389521135987157136973550494856052068109768566101,568963797548903444367473548187449062695956682234357559523590031769828297744211001268281816700626237760854,568963797548903444367473503687100000832811550128903800074717701991491488446324858235280941053310310393175,69453588584284628004396929097993155656404255935677939978950922708658169928760676957183588829258425688,4714346501600092768025738388825,568963797548903444365773453496285194720722960759746841774930009635451044589573329322038128918149883602266,8478221260739914243926879621107932043482945913910553773972023007703862348899842998118135682409819,568963797815975165607716095470862361095885435558711095087151704938278169261538059178223439036490197345628,568963797682467827718632438329032306377060942644379133442358667735167320380581888968128654150404082345309,8478221261735410656623405923937765989570185246903102307787159168204327850724070204162609709688158,38182514110632894596992761082851005660008806998998240969790845350891574094677731643479319482867230488101252080991,38182514110632894596992761082851005660008806998998241974176189811389387309735900628300962245081085591717146633568,9321347339181299708061551873923422065904703497175657192944032408840071091982544218518633054197781057864050017,4660951429520617016234467905621460651856543826411514693466172087175751168836818005284732072538232630682953058,312791155594304672538564698790715438366792147156689947598425706591117822924599265926270506478408279206882431587165539,38182514110632894596992761082851005660008806998998241974176189811389744143439140577183651309423662828613382808932,80569065710903095666536976860167038847747270701574124747572868032314661393604919775140151501407351994760827086181,79967838809712994360197269827388968568739095969053594860671801543602415883175580013613444557820851206784651732326,9853439018090896117324451125288275929870521775476593898795203708148180118516817657492709578056880208981632359,9706655106667531540581358587988942365659541616169823906875998022427417054447154629776228390657832165042136424,9633263150955849252209812319339275583554051536516438910916395179567035522412323115917987796958308143072388457,9780047062379213828952904856638609147765031695823208902835600865287798586481986143634468984357356187011884394,9486479239532484675466719782039942019343071377209668918997189493846272458342660088201506609559260099132892523,9559871195244166963838266050689608801448561456863053914956792336706653990377491602059747203258784121102640492,4660951429520617016234467905621460651856557309675857383428481504993233045761346894322503711194068233012487533,4660951429520617016234467905621460651856543826411514693475152650343147261807392732848636936350181514134267246,5084119701715686570273469592603709509179368403388550506742655135507781934215862411167015385850437485771716423509419861359,4660951429520617016234467905621460651856543823119902584738304420291060637817152260347148117610706949181121904,38182514110632894596992761082851005660008806998998240969790842359563231713903440481019253199803289875291951965553,38182514110632894596992761082851005660008806998998241572466204664894757684886218678620494711849114665100391851378,74556796699004270321144473087275186994937403878283843106966832353036793265334235524500301930393316553786979886451,238303738990206596938876381960951488121144899650955421220237579389572631089650843166055039822173412777234146226829813363620554100,2107400926288140008289183659907794649946889320301397118316424559363506621727242779685354201639778163754177616096947411254605969991029,40888090232356409448116312696814400433207738368705708166655949713937777210559861385980785144340757314378808796534,1191613656427159821394045201352074273954914450184309405988120204802271508394962461595133876956925809239415,38182514110632894596992761082851005660008806998998241572466204664894757684886218678620494711849114665100391851384,620619780107341602273885283555994781963628706059182305755982873456402524892365131500849214181205066038659076549879161,625545331550389955686870539937188270898127539360064432434892141816008525717968942995746920382025138380233118239008122,8478221260739914243897931598798602994627053167658381797008705511537452207889978602116157399999867,69453588567981377485908089661917994199045655475853420229742937264201965770282898943734440035476415868,625545331550389954319838836947805818157909286080243008311489931005437389469213760673211702002235808825656375051920765,38182514128554680323515753916722154717952599798302110119106759365779149211858361070353185457446970621155266897278,9780047062379213828952904856638609147765031695823208902835600865287951035641390692433104431788949068211922303,2562385146628543877435922012493540871100761267698021089480922350758909323999069589965629606202951592679855375201796728192,79967838809712994360197269827388968568739095969053594860794401186140891560786069449157418693811640714230862292353,9780047062379213828952904856638609147765031695823208902835600865287798586481986143634468984483465774013457794,1408686131779297358552104624546081465934991509179712228254571838124490161513150614073708576919092340222455984333247376810299080418691,312791155594304672538564698790715438366792146935793598252451346934904784156879707480471748633067321766033038579443076,13993054128822211940433036458945978733103962886553576193759905182967760258362275130463801090961556249637643580731978407707403909823833477,4660951429520617016244416131115688823637232280241084667673066646503234126479627442545041428834314472095065478,9761699073451293256860018289476192452238659175910264461979408954025756351851073680983350678183432030450197895,4660951429520617016234467905621460651856557309675857383428481504993233043102647513837428145341366745436366216,568963797548903444364559070510432208478583655966291184500547058714994267794527638135355849274696673633673,69453588567981377485908089661917994199045655524902264676484049665566551211058506054371936867843155338,5084119701715686570274836924700247670411017019708802852017812742160541376635957470183077443148940756865159672259879740811,9101171472046152706334875215644293289552712685972583278049551933054782740285526735903957859006771594560382348,5084119701715686570274836924679875818131587288169068775959818654100370252371306030387729638506006612659508061332991747469,2562385146628543877435922012493540871100761267698021089480922350808006055277619356187432877916105432530294182812598773134,9706655106667531540581358587988942365659541616169823906875998022427417054447154629776228390783941752043709839,568963797548903444364559070510432208478582009658191218522054142068342504239254052303913428972958354875793,568963797548903444365773446085591483532486453651203801218903907026172025988577230796752752411709586646418,5568289090780637766386785955687578649762931981455301711668024636922946498048420152169222190378605051749413603673311913363,620620080775840645785335643628382508444731739702464588374943755389799619573617144465255170526156802970018743658325396,625545331550389954319838836947805817816992948704913567821140462051912417900705610852691576037976650300627250923546005,5255594769605904364089467817095545350304682097084535208374296107616223123880179332947146075841403623386195960347534402966,69453588567981377485908089661917994199045655475853420229742937264201803511006069730371048457466127767,568963797548903444364559070510432208478583655966291184500547058714994267956786914964569212666274683921816,23078538182517876637507542939698057295695628599203927035996563226438159859258618237307521783542893792430665093887074394388229351421355417,5648984399470780267859735792295810811304745375008163306263270604608223468250180478387385192957778052713579831503303583130,21156353386434583875477359310465825853262144937645728738869810011589112792014043623918510705248072433431394414544441441363355,9761699073451293256860018289476192452238659175910264461979408954025756351851073680983350678183432030450197916,2562385146628543877435922012493540871100761267698021089480922350758909323268140327224306350979299150931642911422406567325,4660951429520617016234467905621460651856543823119902462132667531823899911006092523289902435618071776573105566,568963797548903444364559070510432208478582009658191218522054142068343168853251944761849880876488495048095,9247955383469784293677186926233128358849065421752842255724829619036404127158842485901609951739104472309278112,312791155594304672538564698790715438366792147156689947597823031198866321110025814018439659838867294803772820085122465,4660951429520617016234467905621460651856543823119902462132671186470115614308232591734909516178987480967652770,3833339953940849242443043585640761466396523828378035341805608408047089009481033896008175516124985370925225097042050786723,4660951429520617016234467905621460651856557309675857383428481504993233043102647484122030171048208324070843812,69453588567981377485908089661917994199045655475853420229742937264202533756984800736214679975842915749,568963797548903444364559070510432208478582009658191218522054142068345826822445872228295588199652852344231,69453588567981377485908089661917994199045655475853420229742937264201803511006068992447229119147648424,38182514110632894596992761082851005660008806998998241974176189811024145726654431407422629286676981313195785430441,9780047062379213828952904856638609147765031695823208902835600865377175795836548708732588384033567914816808362,5084119701715686570273469592603709509300651813951980093918395220669576896270043031274424022397951586568833700223936210347,78915691732630317074102782520027345580474790187142667558227109311014403863115593029358577618042195293829838513580,4660951429520617016234467905621460651856557309675857383428481504993233045760697827499788883447343499605812653,568963797548903444364559070510432208478582009658191233488562551294166759874241141960358113930041907848622,5084119701715686570273469492479317200568833499768070130443599317270712346245489461060578099301245253217212917921060332975,69453588567981377486056335200249866904719177410444720345003057810985757632013321760291116408878769584,4660951431708335000429169179331836564360885233449341694579374159662234471514991156798231405130304301681452465,620619780107341602273718397342121511455413572586752943432937811131540543889812540419575991701976540627774889407915442,4660951429520617016234467905621460651856557309675857383428481504993233043766855833822414631369775140156057011,91052789640353611266249290468622297681726928251295672429434340033959179889259375833507191894157927860,568963797548903444365773431264204061156013439434117720106851701807613988786585033746181999398828992734645,1707393820266605516309663322617815760092290725897241373832226605652971704465830818394796831555014314252226430541249044534344028929475967197488566,1022711928802354380022233970708113936403514473699795856649543558147019801723312836928082126263,4660951429520617016234467905621460651856543823119902584738304419844936827535792682431499424821678380436006329,99757478178645828038646971660450570450421823382972,43053832352611568550620920357646707509695955739316512427002233713592099830826429184727784172169851064849590085071421430670781,312791155594304672538564698790715438366792146935793598252451346934904784156879707480471748633067321766013247370143166,38182514110632894596992761082851005660008806998998241974176189811389833362756149039542340145933066394961044415936,4660951429520617016234467905621460651856543823119902584738304420335629459777436304895746201270067263950661057,32298552723571063886619654483269459165114004944555566603837765884761462484148645111239,568963797815958862357076315828263867876896528949535803159543359222773585827567907004944060417864938661320,107067740045937040942628783519070908589411129642474086894511565,40888090232356409448116312696814400433207738355222443823965987404519870503914101798291907891690996827340998288867,23594869066534795696382866990138938442050020842,196503031038176341459978697986050314422191468720894084792543282576843139082030753122706795606156709152758454480969267979583196331506286044671]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 6450674281839455396776785990749054554498324025379613802629605920703390237481390164352221141647778937339293948497572276901697909770161185438022503961460577664027087132660665367211102122033691551832146792902262755249446218108942414916323368452388686484426286954787353546060116205409262452078343935194104561027703026915162201625746583598322452366457292572467595052785560668577265664479117173290518273846547014358354087467704864386848068092760793758700492629331037830156697439707138032289276949181746262056123415850441652672083049311598185356264184085124405836218981749259837830582333900196892853324064785652969699313105707673600330296678280759105135383567430440418623345114682953265274640672422482059185503101851194111286480342602265705252605643270245836952730995009939741271606939059637293932077050142103261597983532087271882872270192647796569013592616722353782445224279876359411118684681891585370072059720306604096657055016458697235102628528181071824875219915895098242684169290476162271577263306778002213063359621990942314248455952501846973026557568303150932223910627899797179649298401589769813018809920116052747858082035123270887229426787409208841459341235464570224328427857067691609442556776734990871981965773282871288332063810623922632934836321094629813693621636244738003526539086326252943490512822960361703962037233483875220221093670880878967461620665128721389607444573086112291061953820875680610448311403957282156916032563401942552646685716228642275938671188066746004472756498219840483741946317842817928229343828607971175570452703867719400286770110503836338065782861819523139997905926533503519109458645940285539399008736587310119288459137367350368460650013654675592564517652998013132055796037623279574836159445877292136287813368398240020251823957694224054445721632309492867930222628669136227364745096787389632118654189331715435925008141937030394435135078308268566748967355381762745425797125368841298741717436481311702893269468697852083371082129008126446264908687413751781276167328696314372568356931835158853617428915291654809447495615450800884904162317901965802503196821366598195277378006821193103864256213005360667110672934580516260704142523360662255424937281774915302404461087513993521819344748828342114382773727858632604039058162153091007860775474705042359635573622052020193720618670049861942221211223449954204926353433487847337960757814412996078021276344453595584485178291053222417172318679325801913194563000232413797025423947336024664447537490302711603583017772525021707881080986342940021398144566105021723842184139285294994755913334608832582006305101275677847242753428989439104331825113443159453850038973124826821266476157020353135141093046170955610675506496570405597599596374257457031931473355477550505744618213203765013561557006248540521447985805762312342174205846078653700206901607949623888733941186629685572928179807229407888384478069435989715689425963450606179778408117256095110252168550776383575127005701407831089714773905117423124233434277370599847981507824621681340658355508760174951696941505268198082436841768468730458895294146166031252514715759529011812766919746130274863028086208587112114181282835193234970962492608407959005620933521615919884950133742128612737903685624330540787125822837791309208489991962298931696914733586175698935112957762253979159971388491726426235294163804918613858864086256959889733325574694129228659167321172857957653986162538777954477039759050656652313977886390214633874502)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [79366942179045564381354037837532524680694446496708385310665381733088248181160440722160885160692118545831978706438,23594858167529844208449983543747379276386772488,45037020436504928361568885310300041807877095351410209266023387994494007284589272015904253851257324875649478807067278899783180,4660951431708335000429169179228084136539428500116989942344154612173539430299806847468104771533720588398995132,74648409204481021833455541859741810694868194362288454691562783131158665398526597261934119899946395492,74648409204481021833455523765240137441578157519596579156241060485886804064770672057855069315701778362,5084117238639342405827668242890707761147903002288517673894528066843728595018870090042748341642444321416425834482573092795,568963797548903444365773446087402170490059651641964884288884009207673479329644076050272750966871779551164,82973973315665688609879999692552963640733208457515778331173599798096044100433697403838592990787656517920915302333,9112354639218874735529238740874040215036396181592110176270805427622508194456451494326094667032573,233962301564954213651421260540050712575]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1733434094823143815445200804612369160402964601839560308937074765038489207593031603748121358628737216002676513211499192500797903166736560933637016157405765586345848045216954955667859822399868313669111814456727779133259605032548831773901408234429590417484462636721479596453643982143572143521150020723465528311266783205150786891888982249599929920076231444615068760281605016611272664300661725929118698229282758035437348632738453829453163428628595788986248740592497191916796808279383533035627075511964482428219081171667559292694658339668366372905971241842623831567802959697819775141549495178267383875590003852346816339977005489808661414640121390552661497187706055005052413332790680647236952150867145683519857061975112276979004329595519787677852697080798636382607292042580496683073526275928456074884253024108626989225260843437033361750689099920506749163397326049714513605821586044418700150316443027511466277662582207135005361563314000459631739552657691885158045331236400738367760673336915305855384511317552382103920805418728162294850525516565274947276314117477893522718721441971937172565975722252954852122995062158274172493490011467503671897180699905411593070789691637996681797972145826643353119079775017688395657141650460406573203052220368403527782622305057325778709060798000935995895418440859639207197796519778622039565606471351851583178266929622007574211745531591977447341204537790338189398896758462069650043005897595413220306271592522157881886297690828790049647312351948198275549534592121400893968904258619868401602786739593792504691783933056463084119105421528232970796224895378909939632622711142252241700378890472293362931785972860557946296811232476360919437940093828312096978320029535220910446790294194518991314955047149180755677934369319299747160041157274247259996060820247594609987049941786123139190419111530383197120104467515701208817771309826927156923183472079924349826664469074932938841616140197480790440041704333504062148292475586082159243636712521866147517100445904385268270223657941120905706013869765292550000020950812933556560814977297044738017094237851818599786583557369456269775589488244718107320809275905910456586811595497055416470580205471315483485328052943671270815303023044014669767088342232145576090188637700822783736042838792500254472553621366358779993293814559721288346975190003445597942528565974592552663732800242725196601874276359169755121624557774261574946637856321463623976359499095094377007540626504552777870175284786018971856303388830300293922397828874955101855966099919516614439558859099940576117012697491723752007114679052906015485651463181429848922249630971689080941675507973683743082792676204364000741335145097643986457672828319354275822986064429156831705391275830210258425588381106450255826467651179714724451137789210997522827583587619237900751059208920041366161268408976)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [233962301555014425119827921705714100284,568963797548903444364559070510432208478582009658191218522054142068342504239263955824227712015157547870348,271182714410918124272408408377535506589,1568534717457428492554578770783996843954052052998531240,15083312215265622276257021118300640169303993225771029463135874259365739691690217847289104792967539457914203630889649577959972431454120107,4660951429520617016234467905621460651856543823119902462132668628485269560727398769793392066256754177126541484,4660951429520617016234467905621460651856543823119902462132668628485269560727398720272162831866926161541048493,568963797548903444364559070510432208478582009658191218522054275938141262758129926380658372063340383021230,4660951429520617016234467905621460651856543823119902462132668628485269560727398769793392066256758576246794415,4660951429520617016234467905621460651856543823119902462132668628574630433869325181276839073343165972638443696,8478221260739914243885264851308348901250690365704763211638542147157967091969415776501488108546225,3369341928972107855239245609421470270227904818728813345504376357927506292492382064885607824567233166409646293459941828786,69453588567981377485908089661917994199045655475853420229742953605730134614029532028888961431097157811,4660951429520617016234467905621460651856557309675857383428481505082501364757602164712980458703731998884735156,568963797548903444364559070510432208478582009658191218522054231336652859863485012069358384666260212394166,38182514110632894596992764066911907632497407142784482806574070303304358587236181214343802238289999358260716611767,69453588567981377485908089661917994199045655475853420229742948161212426177915907417767334560965699768,4660951429520617016234467905621460651856543823119902462132668263109860228001669218872183887185999263143405753,69453588567981377485908089661917994199045655475853420229742937252902716470102005629802602332963317946,69453588567981377485908089661917994199045655475853420229742948161212426177915908155691153901700098235,4660951429520617016234467905621460651856543823119902462132668628485269560727398769793392066256754176858106044,69453588567981377485908089661917994199045655475853420229742937252902716470102005629802602334573930685,69453588567981377485908089661917994199045655475853420229742937269518066417407408969172164484414941374,568963797548903444364559070510432208478582009658191218522054231336652859863485006024286456626962141128895,4660951429520617016234467905621460651856543826411514693466172087175794718998014475835727808943244961074227392,9688307117739610968488472020826525670133169096256879466019805014905222537821417522496005270784070382895868097,8478221260739914243915119487044767117385239485745243399002535151918074220175003156473123489032415,4660951429520617016234467905621460651856543823119902584738304420335618568082995454379839807429927960060209377,299836184763583539072084195,65538393181152750726028495741260365413078319780715007289681370144678121324469686773855355438902718862996103342309,568963797548903444364559070510432208478582009658191218522054588192152784949735423795765321799192807581939,36997502142332281569483576286914827,568963797548903444364559070510432208478583655966291184500547058714994267794527638134617925455358355155222,3288119874385482498208415918359,8478221260739914243885265513902972951964352903699565490570227113302094549641928799994104713947418,1022711928802354380022233970708113936403511480544442602971666164100801541461130876244379937051,38182514110632894596992761082851005660008806998998241974176189811389744159775354917049774003059975801514483624221,568963797548903444366259231879746742645317931603523504620737189199853038715936060850437016109393532528926,312791155594311392868219114787768088387230054420906843940082873632595391496368992304392504213234274854156332876015903,568963797548903444364619912313039284481582056672995212424185468684034050651969049832873316458675226913056,69453588567981377485908089661917994199045655475853420229742937252238102472209547693350698802823145762,568963797548903444364559070510432208478582009658191218522054275938154555362695460880642684292493897476389,4660951431708335000429168450712428164468650432304557797440458316649632339689252311324850650669417237653334311,3046560694211244281532255746369228496602799891789936732216895445470602303553813929498892907707179086003383946884866484522,4660951431708335000429169179317015176938576163594609723810998441008781828442352961533092915850683104280815915,37971137020589300609477045115300140,4697654129345215395893955191326355587866509118582390732260583442921476135008997780780432561759929398364055853,4697654129345215395893955191326354683240811952049613985612263062547196031337242580463526003497554336542730542,4697654129345482414646789007849973646252170862362827374206746662618396185184711224202575160246759158410488111,4697654129345215404044088693174200046801075112751200526678735763900139549190709463497645351836847818819086640,4660951431708335045249930601865138426343928655111014100175149611684474219427803886893729978513206236537792817,4697654129345215404044088389609932747129033235483053433288616179568449802721035031887184490964700923850500402,4697654129345215379595180582217221192765558173468146096116785314953607353936870669255501009026061038652598579,4697654129345215404044088389609932749006308241810086783470869774107800725787736672317529633968907512723908916,208422095869630561421613061559605446037371409249582833208564385582541678759926293461001655068732910029618547630553305382716500730382624336181,4660951431708335020801022794472397923737045738137131234587752718349972096105095188640925667218844741236009270,568963797548948263137903085612308471942808952843779058799418367472767966419017482124240265792870311635255,4660951431708335045247941308919470331421471329610802267800225664565192746780279951810310326286834105350990136,568963797548923816219388645950594498705453986281288886882498254861396309835250411264866574309946493610297,2562385147530659487147333687799041163916837805574575421738042556331949978063278685382940096547704935489802714510654548286,4697654129345215395893955191326326639512673322074766183246060954896055913108267517595645965090838192163236174,3111279293986424595881953130356140250201827568878109049994906264645911880958905245194538777289639632985342362328337469447659319306661,1408686131779297358552104624546081465934991509179712339424931260066907110416151636372020318992897069139328322572498488196937497553325,357443541782773208059427715134169838065396537654475553274322208706961873395255209130418108163120512660561044883674554986462816691,568963797815958862357076367703119846127148919224221774315027016393671628421380499814099694895270337817077,1227449572302004688762964277843883590928500933602066301693544980681039014256667417394659235159702388189686,1034939118742665312974275494544476184234703413782319727983220801506161769465191697641531091450,4660951429520617016254860890340620852127658148018659523867115667261935006382485134958036666561223802463824380,2950330421142338908287715431898858733702856260697259538457598636420839789196624166058028148090047982995677613257108112013551147788799]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 185538275705090464942835751231880897193782906080524172105392257485656784798299638991217226036506074356976675662191463151386318771934851427344221350961854913651490544694301083550458501342469086072525995765207706766300217597144890991520307017981348718707122337809029583323857634041440268407904199295933148284818306047844566256461926105132865231423128299559457230093898232154872305606648442334883994286403886513871445956244031879917772335283811429434807782111997314594808435877767881449751398544326795776709474005258275890506800616665839010642407596959916898457648502959351627893723725388423902234066305154005596499259802993381069343875645813162480769787553256006974249662929102986458820967517551110486461875753125102591216493982862172470218485816564772384441599026676494405284451623227188553011225425187105279994911000835397953514729090411795499831613147195008491478024391475792179093750161137363481302945770547701832649964528644632981631864540403105013884642009514377712132675617903273396793753455550521558099620265872664404747776311732468155388102596535153806526869464830650497858730107491728237387086289074700956891724739705470318888768115672721143029616205913791672281171199100932045744320821942849227596653958514367817638971788412223160183611401135209639007775705972813685305731794541442639005046205484713955916841467222070981287348939941604751031941991535113823275531687264553523757124460077629231272793290476561651703398204827906468325856459936185238586044591910300723304745375437977735807289572701013482547464582490723123833296876273736648739421437118706642899426350526752943385681705960803059655082026345919509223876176238180513654866622298015252233604570968377603156483829001573243892571394322306285187363117443572565094746438221301030414139147375981354029148623500097955482344584369629041882141598066485407433388955237319338726527226338824508861041794251691477839044518158757425780535118853882085622988857302285613139523857334531669912716882421774389013690198500151329066649687747300861283379574098444438999123085808556886655057957606665966320876837517357497773250903601294546013646795255868695777155462711388568375057303863090130158610065294360908937356443547945586141453078255750465518623139341350348106103231137781115251306408606756186407030651792136026428057923673970041327387384390427685614929128855963726501818271268207994517477071667496022983559509790888035079138425173146504575848656490894694621895801568608176603526289506013409150782311442392685325801740305479669562379203938809452886583910500096933030591223178677024997931777161812027145503055945574358634378777061360150781773062267645470503229416782333440853331926826093334849046139808459256486288467542312975774517297304383893344114595930987375011916258024541685126003521630138205162008504916102297926579093430932002268683324488007105501529306761622705820895527366937121591092507483325925692012472195988482638096948725884627493533137782772469137151190449914605702421708088983100097994177772226009960396965954501812007948518117331788868407717862802875783243306859372809961619585405310474396510521786540678230965611263581136124470)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8478221260739914243909691732861767920724759595822961153321913121305693162719475485315967590967867,350923655655844257118882007346565786172,204985596545651556892991489887617775736952730692161,4660951431708335000429169179228084137091595182619054584280199433749242960129480944256717331598283913509841474,1022711928802354380022233970708113936403514473699795856649543558147019801723312856719291427395,41650359373739602730028376121326667277838783081428981424987709222021889768746204153154853545700911854669517091467838076594856,8478221260739914243891599218918437265189826629415353667719839686201488754182024576970747304585956,5084119701715686570274016705658082188720441091693703545388805475657195818402871630935494082083251844658458940973837822693,670519418897289239575313498725526563498999701473176343,38182514110632894596992761082851005660008917480864623685046120495117151424122843750267775378105078249392850447130,86382287251992273227748857096167984067514070959290018587683619,26936040320434881524086893888023333,2950330421142338908287715431898858733702856260697259538457598636474759682530925445647362178269533091441682702433476154501726940015401,124842764746381149905057857752455314502381041776579113231605605539434604497911904443935616,69453588567984361729268802673827070232730081126081949699488821370536261926430096662171281250981096321,343897017576061876259868907346441412555773879613182948583098645764063327668642256734554544295181817159158813621507523822888266627,69453588567981377485908089661917994199045856441197654357976935888265382150201519210656307641594260359,45284896247278657572083634522290692719173689520753143913843644356107496652588159438841046068340783341208098525916750864821129,299351711237810101996870310323865316227684427582516106,8478221264222026838672339134714677230304289447405017552445757632357086499827821500705299241216988,6110449276795099410375591424155270042490527713154360912989167521721775133118205866535881141632111937455238109,1419778842146258639357299155244322278541424834071321277240203251091897280948904848159837001824114830729885298801833889226215821257716,5094204152225527652560004942435893392466345299277038164451158451627964983559059701726741347829350232352733008346247965685,4660951431708335016726950841573693341527621863065233331579258741462931841584428210560972662758096617842256887,621851092800978929749102117333313298895858717554685995435257794417722006720657335660488729941081320315252149965663229,8000292136371185391365873773848574479019027057538671680196523756471181315680131266609594248706728298333449214,20991059121181031443955073126347086816057436304982189758906161304073666836985694539272370197099320104682992755176061058264063]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 41981123048989568853394637932846850368424707973175949904911396235552471972059118298404187801521954146413863784407124104463409717593266495257480751446852881333506164323915308236441232991924434377112252152873528538081330847869204833496629027883514165596230971786876734769532096589118629734119471698303989275692396026770174272606320861218347890634877393539900192952814555368216040006106195916343855732372757614233105997990941417314091300729876682551732169872675272256169055694621778015497738171074151191903950065668350340607469895313128179129061014548343645298702582741159460523673798151873339919236520153815380631554719989833576403360770499179898787279912115974857651538048586739983295840039714989276413231272057319361395103203720276787721334565567529017333234307457148776021419842485722395756592177333717735182881369598307121175609618340306273907846863626007028474142170400628707917002015905201319710044501990057703193137454895860639102317768761763191728492570633186137074992264495989236837311307203537137500033158550361603059357820350772673224284783214035005295265467705725665538592228401154613139648412944877494212133675443411537108537711211957012683837675239514372906579139643994243639671431361767326220339002345636463778465569119600695087641813905226159492875438524467160272733943203304090298745368807559362072303112608262696583172832652989364657161173306702593575603419078782158406264856641527233874289015647498844376841651055441875761517232107587522007833922610013246660130058413249136072149637960472954518422888819053438068099288835521215629916150905621293024560072356288864639678816848516319185213403254480518281153200857589922913878437137156711454491063865219586314988581877970160000855500870059136307736504221466958397344155397429905667819738496096263516235355308215751527273558005891154973661715461438897216102557454291427957368629479185601791834292337154019446128891945640813556669690999587519043969960903536052177141054071668055127695268506750687829124430635000165428694844838961077918669409627373177191747843336315839962012696188184614141933891546084904927222368576421514782540854793402203236286392072176114531050758391744878448417738673678061116612431265691228263638703268737219642122554230321023483771746466772775232315770491667967689730120996572817403393110392766671839190930860390595901706181659002760721243020304703483417766472227449755712154718888149505653004713469417166546919548749921489337120598107272869393106748785180346135004666867702032033234002565959440459679907923700421750377333761638703829943542902168256051937368045480926184235498858547775777688510160459052893395726355067798400142955802175012768316653414064887875231602934026538875526907033924345162372513559957469915633249417400145828321538706019023831782858241306154545382780423974727973671121436465578889250982372594863181936374005479909309179578361524214486948268255682528220787283350548114209251875371398210284443835981330)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8478221260739914243885264851308348901250690365704763211638542147157967091968677852682148984761353,69453588567981377485915516639775303281443122152465235891624202720219000323726690653336839921793608714,4660951429520617016234467905621460651856543826411514693466172087220417987466558662180460901463417317251722469,568963797548903444364559070510432208478582009658191218522054275938143256924731295140794929962982419049703,4660951431708335020801022794242663702825388984183934250663080727116919311573775392191770729830776940196375784,4660951431708335000429168147162986777003768642791881866720724087325740479084931237900648736707429873601326313,1034939118742665312974275494544476184234703413782319727983220476740020103181388859505685671256,4697654129345215379595180582172733510009203898663179789347805046354644487194283374935728234554781949178785116,271180037132850445646239468687337467232,4660951429520617016234467905621460651856543826411514693466172087175751168836818005284731334614413292364475745,22554891214652225171886366141820262,124842764746381149905057857752455314502382137902807111407414955409969915814999680377531751,568963797815958864346551616402133891183753585309822923037059071494438175205421392923410694802331513498984,1802583365057166528735990623593,5651749553597085108053427670187067125756258289320101702258224023632251609172853957458396977920349138705296746,26936753379943024444913925890682219,568963797815958862357076315834596247757062258386762341402205979183499288113970125350851897043297687940460,379282492154407495312782782252420742301247634686855357603015232038691748520573364856254393343477717712521086197935470,40891804032533493234227030160846192,5527941436435383004404740542271813076071007021576311512918720635088450894365085039270107007571693378859114673492979723635,1708136490334742668509892145867429044568354844549997093964832175655244172163363654405401353870601431880555887970988876217184308800884,41979616403327865754378528728813648992629305370499366636791661400808521724289491186908579400309216350282084792614026020498806,5318293178828810115930768190843,5229161496000262736144474484092,43962784309698160374179806367449587576821786762647289700427654069183489434808461725239109809499504679233242512998460440030589,20991059121181031443955073126347086816057436319806292383752080248940890382759582197971354236982270052856692992914890202131838,3105562016171714070285684137763658110299807090274253126435846176948167023996151760798289575871038416899387925725541925083491216764287,224758866656804416719928698514411451955199140694305739747522387793149645502719549049274694814794353513631278736735129027156749696,57271523289786670045873329340016815536180499816406883242020049221928560663112280747311002842851603379180026310020,4660951429520617016234467905621460651856543826411514693466172087175794724315575535707669743520739973581090243,40891804028902878276089079190433240,312791155741119941210241056080316364381115111223173854354502470744006733850532771984621586756505523289452612864290290,36541956938209240966414832803206215359824759205363,173312846941681962361158391199444484589056644473491487401376246781416996282002056494922660773464337916113192119747923502128279039]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 4844021673322285610757636369446890156276918021906499757373616160822092662112390846530968234519316784826335641619610446303896476303093371934128403322442410708654711488527921293497020243503058864445914721235803285758149991444801968301624160854047966036644632861296255039114029640754326464090182436231943798958196036035132712035420289326380885071481357929017735632444814834400836232819074991174313825928939904311106368729385667712682250062431463902422291000513051603452157203471623333995066884865493637986677758769447250070994414879369871434079009804999174566574328441881580639265767163073231001651974005842570219933987148113564976198430055714362735028694488075882168830316149548503328515080063975266700868921068812506532506778758227534478875563514306665419449715415761800659116424436948562021472359571653067706806041177298498531901905952630395894527936293817429330681967506766254601365169571106251676902067234518357137962574487624101240236196807800534399914802568674980831494073102306035400458929066020604126870633549773598820379714026756921431726868432272990062813346293203326370769041598848534644322261517556750369538022102310770260826232752016085804415757143312379593245021684245778675670917604266282231206143840265790988809360309114079351141040279772897097311523968462693253495085331294860415056472286565127883206021958284409513995386187013959897321553587401140315372293574802524217582140906277646007713333779643877331538881462944153443623480887874057656832401260690335725960005786948541667307698030017578362851036135122666735220092241551825590548476846323695780874213608656032098282772396997507394587413591701162348015087284947369923087754215055181780940908971126699202856280775738041399229255869966798628908568736290580722072796933463909616169295621330431487567272412835588872171894352204905612640006749367385248762028139202021853018847792581770821451944554004767973345486771502340405842598497608560204876011264593714606686542492776769690836625436554951334593546799589555731322407990226401872442570669925341230050203126815506456998375875686377367962146786842585963756172085999651786449209385521395520510561977398270035629544231901362025913470270862289033653153299643402194739475136886208635633629098803332885925522506297286097357526579298553606540588928261822651695094333094047372066778726074930995732822522065426175165641133175331444431380168254415833476675375117094552836174196444411450522677719286894504468975338073780099380004246518298791871242318713044348630340558105207909098462445005792263924309468508091313396865474705578733085679738027775579551587313471180379154360409821312141656258172949697442840951678056552718651829017132321502472478642699808769430175658484078837691346656687263998266692151919890745845374467281359069574368272815604979378278564909207424305905729174010047726303184883528473247859182968260429755113207786620278073809788632498424199074799174983445453649793886879374294226631842635106704976555101)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4660951429520617016234467905621460651856543823119902462132668263109996342942604195620284301658856504453869316,69453588600580916179345469875475578170198044622566110977651035043971472984391893951723804467570781957,8478221260739914243885264851308348901250690371692170981086899407111491979643476398250534545501977,69453588567981377485908089661917994208919888219494240813721736590431619282095041202995801470508576539,69453588600580915815072814169637932497548174237496405241271964158937223359163145361713106237954043676,561516770812731963036705349377830236007102819880356936887006451021646247650059532947041188698907995136187486630424349,69453588567981377486174890919004296935141207496346702002936595801568667267369087968967337487032758047,568963797548903444367109149520095499113845195384191680324564211649067484488144806446550859509955834261281,568963797548903444366744884281415752536574783264877814300093154576548559398368311516673640706727479455522,561516770812731963036705349377829628923073999340022274555160568671987921897922329153440797507529951728598360002768675,561516770812731961669573489399584176287092167316658150918832529044946733171865640654082604973027959998632732076912420,69453588567987345547248179221779209724125206659763254054595625099110458007385198977582848060743069477,69453588567987345547248209979052913386239616045806146987321148623950134818160021958503600162668130086,568963797548903444366137622379662660158021022785986228805149047867375006886615530289619851864281180122919,568963797548911594003530676091163946761172196662024374133422760082562149968972880273967398646164677046056,69453588567987345790104067157788069458685331227592484101544032897599705967685747405931781061529939753,69453588567987346032937678686004203323618069580532347431844887779117146124162298623294816712181002026,5084119701715686570273469592603709509179242411642589907967539244153238483547071647459370357217676416185403538592996896555,4697654129345482414646789007849942883898512271438921907196213141097485003788127258691533540531171431928672045,84326733843341228831160156259910760655141533652105572400384580690522282529484032771341881046245712768433192546094,4697654129345215404044088389609910131155077604704866110812336354162990306522509991764727624035328365428846383,82523053139770924912141035161576549818117009454543982739681381224385545998196013486761760215486210404504666484528,69453588567981377486234212655709419411143647616329433354564794751759501782501823688834221404409933617,4599945386497900229997146025161392576100959554500489749933653017151821584297413081818838224948875279769669460320208400179,9247955383469784293677186926084907245631993436713955512004672013060652893473276465795684184083825420459421492,75759250501384473100734540981726344737189834703479198289251947351113280095775776002711080516310516795893583294261,4697654129345215379595180581980053662279185493778302267271239679102122454195247362915970413784127670696652598,5084119701715686570273469492479317200568707508022109531668483425916168895576698697352933070668484183630900033004637368119,4697654129345215404044088389609925509791929435762070803833782820525752068942348397152139114495704416391376696,75759287204082110081238104770777759197184770434477005162890817447920722475258001176046078254604738441632345599801,3105562016171714070285684137763658110299754122365575283179965954199217134518841115608205866599049440137724010353971895616098044849978,5084119701715686570274836924700247670411016994377295601432260491344665931944548302456328793044467205639787020777542496059,5084117238639342405827668242890707760662169073035814313281603567127629865898298490804217240665518351678398929787223650108,502413761518158164636881277026271221130777462509815431159363735832219477365059745024041093051300283017026532777504573,561516770812731962216486327584201067998357219515675094130793372098193060097775505663320962777134470149241892124077886,502413761518140242851154929237432087109136732697336208873822501635193795257180163405806323647015597052991519525547839,5497944197044094126311881741960234081503912698739244986957844148657528677596251480332751137745066989401162654286939795264,69453588567981377485908089661917994199045655475853420229742937269518877773234440095359784498770325317,4660951429520617016243918200721125184620209393050306660022373715980473366800830453183790501913157658596192071,661253098997355487175654634441617870172154383439497275137477089526368846795454942291392026436795400102628392601497416,103936545916166942414124598153401769812592608458963180128127449712733546295423827922600681372719537600422062152917585409513231843332659192335377524436811,2562385146628543877435922012493540871100761267698021129925780673452587878019030843875895468480923393934040278887989096278,4660951429520617016243918200721125184620209393050306660022373715980473366800830463092147404918373912546488155,568963797782584064920812088372908949155102713849327279674024665627615742231935987407383256217793891250013,38182514126314935581337944234941163855366281375922939434925723527631208550325730403817930994955640253640542892025,58754782876133629079013097143631176141576947254976679690386999193654079484,38182514110632894596992761082851005660008806998998240969790812413392943111436304608608176315422044803328001552383]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 63828046778754912063020093152415972330582844483897664636984617886639462136357682979261640645949059377759585644911077785691615066731538207847698907724922746129403697206565240306468380976386211596255209371442992459852346181709917220022633384919765216138982472625983164597138493252439208920028820612365685961338069110607216394247323176443930002012897180287334255928315223313412727566881679313103291850664041970553851180373411659215846375874005577108314033051637667982296025580297820808527518271838334487818998521804931024626549273197599196074300272503944586885714235738713675338751650475131092835888608665008319561566670469787913716355726537924252678538005768077017329116792020895695130814972596753613268419628936916925877424689365533098055001559041725866992736307015831500350585010226116162307630607595364460847869490591575493419594935482805125976936600484194015982410782020312024239445007023247026065692379380730302118509268086690124294124465120664426540271628630178326607896074342412020457211709041799343978845196762781947612995631868116131869050313106599050112076786711034663566007848974809539340752234166078323683088807134566784548272178182272123622719599583302974735880764382557741373852578378645412970193187885368244844607740940142753712833964535777153745445882488039673912631921074195320640423496216378982394844264610625390997136030143733924274447932510191248475983675071111381128671301288763734992462248171123518354583748436272874102326921748432899555025026907907492419517041535522083044689808416684328332121777744688392817175559820864474212090758433075530104918852325309160734458723925103627211431642846289906161603522471903255397086384937154061451908238991697162467890052065122012715304675936585834055760281198513855660988859645038463277054591002112322778758735356838485933065733263113873568796923749309570854243368912426416570378986172782521485636251696842845635917284177952462940694854371868014914517911988198349180768523750613047710747323061716060444863429382385281370786127696969630119988211152986938625827477801572388960800070204609277984177174595419517256995041879970896480235787538671060215882353050433616422723233323002237549903114061452930006766183832715355755796786623247250054661572844952627173545142710145464733491664833898789543984693626618033492676841459941226130815318618725018995397011442050165164001749319220464003203504665784638902177130576369115509449614149082212500652365669468925103171993909776495242506153177134779919002019466063049429620944720458062675422667971148724593346762858686842721181345499832589766762606485754698025349139880581074022483713198399926457482910580908596185024666090910892341996729338285251339160811163886300835524985114733305575051325175660369224843323650747701169896292159705101018344684574188389903657546091380685682319463396135189313016981763728341695409790869006695218232658850633361042145997642483869543421970922558518590940399353615155589829133929981464245923467687312697371349266772147108141183019781880)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [69453588567981377485974802188802214549449276834251689298745975544891643836016520216652408501135585745,8492168280807622668727157168290097311002488270667894908472132347149765494248631531686808032823189993395723287228292636522935068078291871396660359638,1034939118742665312974275494544476184234703413782319727983220476868765867267068408095194591704,69453588567981377485974802188802214549449276834251689298745975544891643746884837388105028708398641659,2562385147831254558394294364287177371366009016794589113633711156080871848577166664224929134036421632585382996974321644031]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 20556096548127338223285917067668509065894078738184086661666498997454523897395986516078358245381662990393259590687077826414852280318001334657846398241429199934307007477697724418874709805798176346797352435744784617465627611502793426806492315571987657744404181445773552058381269168166596858196425517118407327665139023935562581343758718364852286436635492884425369568923984838407422573888985415911872540698407909519584224294639760370136685938985906971274134125542536977355006893599967406796077429183134743040195378885414788893915536732731418247220603480325399376505191848548618985861322350752216618199976746088061615679175137096655924283859592164431390771995447593900745419857539753670379477305342871989006035215764820881669341352711003251872437629424804312102015146658563070773492251309040738023356146096999707579115973266313791855066853876524913261175224659482331648623495478083352779052167278957340128800285375822634263656461310501896084170282230180699575856881391249478347617415659677740681741827669383010968806362660741698033702053001385802260198336108662303184001670909744124415694439941281330980803422492312509539039988271427627397545726896478818603721365884408838344725938587805252687719402350438091224351457577081751653286039083517558810990597996463504825254707600198314275687512865733040160131814291689856818825280533308558920062474383769238894434726926373199961259417067401072928121715422173757492209881433513691749571694730144094773873757625241333812616540399503347608023469534775313172765221461704827422024413495087141735888476006458038431846638792703603306990565557622944367110895054046315539738191061836929733893804057850012276864738752933049225345806964780825571979308056986985389500966398993764886620387965985399023578007421669411213431944051960317171912212314627689122047322363077015626674880398340469112744435721097339407490784125842971895668424799555716889794103760995001582391045449094478799179469018662532755640295692394636942138086874747236385857393109938100728303184713672825849733922416128098825724079498360600739894611295909213080635430125877456781256831722354600246376576884197962243965018294777329693243316182840643286299111120575352221362105434081818322366218539720676394966694062530878367643284101541377622732734981210539424308550778517721614883709221556160361767767414286011217809451949015155347010922834284593982470866320061801044701410521329701149280353583305271080742528617293581479477542912666665008478917667958168659951433404193800168951045598832531052755883947951000003917182337903523806156130167691596144375178499454654832233287442839020773844305205349333310683084258221553790932184425119132617536387233401924541888632774252855987208763035549650407237391116215487636249596165880497878410021123418290405095638087841981800010237229455351321420502709660)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [126335341643391761837680114080136252958337819065224576169826718343590163966313441521677100]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 301 s17 12800 (Replay.Compact.unpack 301 12800 115350612404332393650862530258044585170202111375459732272831978283144684109814345084326758907957903552520073069917823442698252675490165085922645066329297359506859647637413776864526640973216659348319775718532437582507392613584550095032344968428152970847839039866602303409797988147517857301389709285463092620657114207214069930046412857386035891469887908577069124219134571113151304555409304430815816907108058726559495002115403588040797135140748692522155652303230124169392367765767226692959902220742018235090396802510236052078533215745554632940165327493799380993115259441635702645616661356790896223477713090308293552695624061123222023123578403114686594224883459161687688557209347537134721767093655581460422615020082188350032529662063188494634257699796489616022078105010578905109002993598674090491997291813712992881939347288574081813802261287023349338188049463640798554203008362575318218452375623725625776541012923244242934304608711513037280326132010891703005946388940905045213186992849235121891652495114823727478047532104388638858857087841349796396027160167079490509822472669558962751978003368706779319818514184952147985339904881331609432106510530180310551464647880062576552457070926873524135452629750082051763356346052033235339869693685489557924940137447790308918262503321850070991816355845451726449370783551516773425445630426143844559975941388819209934127645496899416575059147306456192016281997259994318791429765988973368198900528198416470976152869046975417562910513265921678601298934193358286084203720367972056383784599181912553924928276724534915313002782051748410640114195181733539667315001876048324675563692382896236430162465519865710665946092631271706229608141)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32570059034764256735894276253376620930055020239773405221718779811637038940168 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 13100
  rw [show get s18 13100 = 32570059034764256735894276253376620930055020239773405221718779811637038940168 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32570059034764256735894276253376620930055020239773405221718779811637038940168)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32570059034764256735894276253376620930055020239773405221718779811637038940168 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32570059034764256735894276253376620930055020239773405221718779811637038940168 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=24 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=77 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=144 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b38,b48,b49,b60,b61,b63,b65,b72,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have b12 : total t p u 12 = false := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
  have b72 : total t p u 72 = false := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b38 b48 b49 b60 b61 b63 b65 b72 b76 b77 b86 b112 b113 b120 b125 b127
