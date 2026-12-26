import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72020360486915) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4342021) (.fork (leaf 4374789) (leaf 8246941245443)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39035280089091)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 653673446876986924340606976004) (leaf 18143619719177))))) (.fork (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 61028197326863))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4342031) (.fork (leaf 18143082831881) (leaf 44531361898505)))) (.fork (.fork (leaf 44532435656719) (leaf 79716807745551)) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482904471784551806394269704) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 683387635040142857783157604356)))) (.fork (.fork (leaf 683387635040142859982382211090) (leaf 683387635040034771392100712452)) (.fork (leaf 64327134912533) (.fork (leaf 4325653) (leaf 4342037)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 65426780774423) (leaf 4276503)))) (.fork (.fork (leaf 18143619751945) (leaf 84114854322197)) (.fork (leaf 48930482233353) (.fork (leaf 84114854322185) (leaf 84118612484121))))) (.fork (.fork (.fork (leaf 84118612418569) (leaf 35737953378329)) (.fork (leaf 85214097530891) (.fork (leaf 85216110813211) (leaf 85214231748619)))) (.fork (.fork (leaf 85216110796811) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 44, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (leaf 18143888236565))) (.fork (.fork (leaf 33537319477275) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4292893) (leaf 18144022454287))))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 34636696870927) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 713101823203087120943374598160)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 30] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292897) (leaf 4342049)) (.fork (leaf 4374817) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 4210983)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4309287)) (.fork (leaf 4358439) (leaf 57727112241189))) (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 66527500378153) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (.fork (leaf 4358443) (leaf 95111044505643)))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 4309293)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 34637770711055)) (.fork (leaf 96211495673895) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4309295)))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416605737)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941055115281) (leaf 35737416605713)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 757653760568577280690654298130) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (leaf 4325683)) (.fork (leaf 4358451) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685)))) (.fork (.fork (leaf 4358453) (leaf 65425170161703)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 4210999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29, 17, 9, 57] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 35737953558569) (leaf 66524816023607))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 70926620696633) (leaf 67624193450011)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 35738356244527) (leaf 69823350956091)))) (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 70927023349823))))) (.fork (.fork (.fork (leaf 35738356260897) (leaf 35738356228129)) (.fork (leaf 35738222010401) (.fork (leaf 70922862567457) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 42336097181701) (.fork (leaf 46734143692805) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (.fork (leaf 48933972287557) (leaf 51132995575877)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 47833655336967) (leaf 47834057990151)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 807196751205662003570263212038) (leaf 44535523123271))))) (.fork (.fork (.fork (leaf 52232641437767) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4342087) (leaf 48933166964745)))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923))))) (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4391243) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 43435743043599) (.fork (leaf 52232104534031) (leaf 61028197556239))))) (.fork (.fork (.fork (leaf 52232104501263) (leaf 61028197523471)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 69826438225999) (leaf 4211023)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4342095)) (.fork (leaf 44535523156041) (leaf 44535523155985))) (.fork (.fork (leaf 44535523123217) (leaf 44535388905489)) (.fork (leaf 831958574674898568059919335440) (.fork (leaf 4342097) (leaf 50033618231379))))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 48933972254741)) (.fork (leaf 64327672045589) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 66528305946709) (.fork (leaf 4342101) (leaf 846815668756404478286534066198)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 66528440164439) (leaf 4211031)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 67626072629275) (leaf 51133398294605)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 861672762837928402911926845468) (leaf 4227421)) (.fork (leaf 4391261) (leaf 69825364451415))) (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 4366867))))) (.fork (.fork (.fork (leaf 124801482793059) (leaf 124801751228515)) (.fork (leaf 124801348558915) (.fork (leaf 124802288115811) (leaf 124801482776643)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (.fork (leaf 64328209031237) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 57731273269289) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 58830516477995) (leaf 59930564993069)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 69826438324271)) (.fork (leaf 69826438291535) (leaf 69826438291503))) (.fork (.fork (leaf 69826438094895) (leaf 906244043975736062012593651758)) (.fork (leaf 4211055) (.fork (leaf 4334095) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 65428660183091) (leaf 63228563054643)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 921101138278638931019851006004) (.fork (leaf 4243829) (leaf 4325749)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 39, 23, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377431)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 70927023808631) (leaf 66528440393785)) (.fork (leaf 66528440164409) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (leaf 69827243630683))) (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 4268551))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 69826975096895)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (leaf 4325759) (leaf 70927023808577)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4571523) (leaf 108311358775427)) (.fork (leaf 108311895646339) (.fork (leaf 83022322917507) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 84122371432583) (leaf 110510650499207)))) (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520954880137) (leaf 101716168220809)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 88520417992841)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 99516339658901) (leaf 117108525703317)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)) (.fork (leaf 134704470073493) (.fork (leaf 4440469) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4522389) (leaf 4571541)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 101717107744919) (leaf 4407703)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 84122774184073)) (.fork (leaf 88520954912793) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010224360840251973481320841352) (leaf 123709622067353))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4571545)))) (.fork (.fork (leaf 87421711769627) (leaf 120407060602907)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (leaf 121506572230805))) (.fork (.fork (leaf 121508719730843) (leaf 87421577519247)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 123705863954585))))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123705863938201)) (.fork (leaf 123705863938193) (.fork (leaf 123705863905425) (leaf 123708011454617)))) (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 94, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 105015642808487)) (.fork (leaf 4407719) (.fork (leaf 4555175) (leaf 102816082665643)))) (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 131403384938639) (leaf 131404458745999))) (.fork (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (leaf 132503030833321)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 102816485367859) (.fork (leaf 133602810945587) (leaf 133602945163315)))) (.fork (.fork (leaf 101717107974323) (leaf 134702322327605)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))))) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4571573) (leaf 101717107957911)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 121, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 75] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135802102669491) (leaf 105015642841143)) (.fork (leaf 105015642611767) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4522423)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 106115288703129)))) (.fork (.fork (leaf 101716973658265) (leaf 1089462195056333739223231561784)) (.fork (leaf 4473273) (.fork (leaf 138001260109979) (leaf 103916399665325)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 84, 124, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 105015911309487) (.fork (leaf 105015642808479) (leaf 1104319288916514748262704726078)))) (.fork (.fork (leaf 4489663) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517)))) (.fork (.fork (leaf 4473285) (leaf 4506053)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4587975) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4489675)) (.fork (leaf 131406606491847) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807))))) (.fork (.fork (.fork (leaf 4407759) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 1153833264669805403740172337234)) (.fork (leaf 4407763) (leaf 121510330671253))) (.fork (.fork (leaf 121510330671189) (leaf 134704470204565)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)) (.fork (leaf 4473301) (.fork (leaf 122609976631447) (leaf 122609976631383)))) (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 123710025179351) (leaf 123709622509781)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385)))) (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 122610379350171))))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 123709890978005)))) (.fork (.fork (leaf 139103322218715) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 141304224555229)) (.fork (leaf 4424157) (leaf 4489693))) (.fork (.fork (leaf 4587997) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 4522463) (leaf 4587999)))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 127008962797667) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 130307497681093) (leaf 134705544192197)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 128108608643239)) (.fork (leaf 127008828350631) (leaf 132506789404873))) (.fork (.fork (leaf 132506789388489) (leaf 136905372803273)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440340565946931072008296) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4588009) (leaf 138004750229731)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4456943)) (.fork (leaf 4506095) (.fork (leaf 141303419363565) (leaf 141303419363561)))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (.fork (leaf 138005152948451) (leaf 138005018599603)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (.fork (leaf 135805995245751) (leaf 4497955)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163771))))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 139105067245789) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224686305) (.fork (leaf 141303956250849) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1138699) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 4 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))))) (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2105473)))) (.fork (.fork (leaf 137998441078801) (leaf 99516070404121)) (.fork (leaf 137998977949721) (.fork (leaf 99517815234611) (leaf 117110135758901))))) (.fork (.fork (.fork (leaf 138000991215671) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1335307)))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 24 25 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 16 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 13422362635) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 9664225296) (leaf 109960827043856)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 32 0 (by decide)),(jointC h 4 0 32 1 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩,⟨(jointC h 4 1 41 0 (by decide)),⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138548129792016) (leaf 1204259)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 1204291) (leaf 13422977096)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 548899) (.fork (leaf 13422362659) (leaf 13423108168)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 0 32 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (.fork (leaf 14362632278) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 138550143057966)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 42 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 138550545711156) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846))))) (.fork (.fork (.fork (leaf 138550679928886) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 16912449603)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),⟨(jointC h 32 1 42 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16913031292) (leaf 113263120072776)) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (.fork (leaf 138551887888456) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 138552290541646) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2433035)))) (.fork (.fork (leaf 2433163) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (.fork (leaf 2744331) (leaf 2793483)))) (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3530891))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3743883)) (.fork (leaf 3793035) (.fork (leaf 3940363) (leaf 3940491)))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4169739) (.fork (leaf 4169867) (leaf 19932512272)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),⟨(endpointC h 4 0 38 0 (by decide)),(endpointC h 4 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 1 38 1 (by decide)),⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 0 61 1 (by decide)),⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335165456) (leaf 21543125008)) (.fork (leaf 22482649104) (leaf 25301221392))) (.fork (.fork (leaf 27448705040) (leaf 28925100048)) (.fork (leaf 29461970960) (.fork (leaf 32280543248) (leaf 33354285072))))) (.fork (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2433171) (.fork (leaf 2531475) (leaf 2629779)))) (.fork (.fork (leaf 2728083) (leaf 3088531)) (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3580051)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 38 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩,⟨(endpointC h 7 0 26 1 (by decide)),⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3596435) (leaf 3842195)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2482211) (leaf 2531363))))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2727971)))) (.fork (.fork (leaf 2744355) (leaf 3088419)) (.fork (leaf 3088547) (.fork (leaf 3285027) (leaf 3285155)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 38 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 1 59 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3350691) (leaf 3530915)) (.fork (leaf 3580067) (leaf 3596451))) (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4169763))))) (.fork (.fork (.fork (leaf 4169891) (leaf 18322145326)) (.fork (leaf 19127451694) (.fork (leaf 19932758062) (leaf 21543370798)))) (.fork (.fork (leaf 22080241710) (leaf 25301467182)) (.fork (leaf 26912079918) (.fork (leaf 27448950830) (leaf 29462216750)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 13 0 (by decide)),⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670176302) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 34159837230) (leaf 18322194484)))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22348726324))))) (.fork (.fork (.fork (leaf 22482944052) (leaf 25301516340)) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 28925394996)))) (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 20335476790)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22482960438) (leaf 25301532726))) (.fork (.fork (leaf 26912145462) (leaf 30670241846)) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 34159902774))))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243)))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 38 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩,⟨(endpointC h 26 0 47 1 (by decide)),⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2793539) (.fork (leaf 2809923) (leaf 3088451)))) (.fork (.fork (leaf 3088579) (leaf 3137603)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3350595))))) (.fork (.fork (.fork (leaf 3350723) (leaf 3530819)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3743939)))) (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4169795)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 41 0 (by decide)),⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 0 62 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4169923) (leaf 18322358344)) (.fork (leaf 19932971080) (leaf 20335624264))) (.fork (.fork (leaf 20738277448) (leaf 21543583816)) (.fork (leaf 22080454728) (.fork (leaf 22348890184) (leaf 22483107912))))) (.fork (.fork (.fork (leaf 25301680200) (leaf 25704333384)) (.fork (leaf 26912292936) (.fork (leaf 27449163848) (leaf 28925558856)))) (.fork (.fork (leaf 29462429768) (leaf 32281002056)) (.fork (leaf 33354743880) (.fork (leaf 34160050248) (leaf 18322407502)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 35 0 (by decide)),⟨(endpointC h 35 0 37 0 (by decide)),(endpointC h 35 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 62 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 26 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 20738326606) (.fork (leaf 21543632974) (leaf 22080503886)))) (.fork (.fork (leaf 22348939342) (leaf 25301729358)) (.fork (leaf 26912342094) (.fork (leaf 27449213006) (leaf 28925608014))))) (.fork (.fork (.fork (leaf 29462478926) (leaf 31475744846)) (.fork (leaf 32281051214) (.fork (leaf 33354793038) (leaf 34160099406)))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 22483206228)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩,⟨(endpointC h 38 0 25 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 26 1 (by decide)),(endpointC h 38 0 41 1 (by decide))⟩,⟨(endpointC h 38 0 47 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301778516) (leaf 25704431700)) (.fork (leaf 26912391252) (.fork (leaf 27449262164) (leaf 29328310356)))) (.fork (.fork (leaf 29462528084) (leaf 32281100372)) (.fork (leaf 33354842196) (.fork (leaf 34160148564) (leaf 18322473046))))) (.fork (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (.fork (leaf 26912407638) (leaf 28925673558)))) (.fork (.fork (leaf 33354858582) (leaf 34160164950)) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20201832572)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 62 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 11 1 (by decide)),(endpointC h 41 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 26 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 41 0 61 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 35 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 20872921212) (.fork (leaf 21544009852) (leaf 22080880764)))) (.fork (.fork (leaf 22349316220) (leaf 22483533948)) (.fork (leaf 23020404860) (.fork (leaf 25302106236) (leaf 25704759420))))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 29462855804)))) (.fork (.fork (leaf 30670815356) (leaf 31073468540)) (.fork (leaf 31610339452) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩,⟨(endpointC h 61 0 26 0 (by decide)),⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩,⟨(endpointC h 61 0 42 0 (by decide)),⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩,⟨(endpointC h 61 0 42 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72020360486915) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4342021) (.fork (leaf 4374789) (leaf 8246941245443)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39035280089091)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 653673446876986924340606976004) (leaf 18143619719177))))) (.fork (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 61028197326863))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4342031) (.fork (leaf 18143082831881) (leaf 44531361898505)))) (.fork (.fork (leaf 44532435656719) (leaf 79716807745551)) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482904471784551806394269704) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 683387635040142857783157604356)))) (.fork (.fork (leaf 683387635040142859982382211090) (leaf 683387635040034771392100712452)) (.fork (leaf 64327134912533) (.fork (leaf 4325653) (leaf 4342037)))))) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 65426780774423) (leaf 4276503)))) (.fork (.fork (leaf 18143619751945) (leaf 84114854322197)) (.fork (leaf 48930482233353) (.fork (leaf 84114854322185) (leaf 84118612484121))))) (.fork (.fork (.fork (leaf 84118612418569) (leaf 35737953378329)) (.fork (leaf 85214097530891) (.fork (leaf 85216110813211) (leaf 85214231748619)))) (.fork (.fork (leaf 85216110796811) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (leaf 18143888236565))) (.fork (.fork (leaf 33537319477275) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4292893) (leaf 18144022454287))))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 34636696870927) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 713101823203087120943374598160)))))) (.fork (.fork (.fork (.fork (leaf 4292897) (leaf 4342049)) (.fork (leaf 4374817) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 4210983))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4309287)) (.fork (leaf 4358439) (leaf 57727112241189))) (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))))) (.fork (.fork (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)) (.fork (leaf 732911280207620468745741565960) (.fork (leaf 66527500378153) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4374825)))))) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (.fork (leaf 4358443) (leaf 95111044505643)))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))) (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4243757) (leaf 4309293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 34637770711055)) (.fork (leaf 96211495673895) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4309295)))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416605737)))))) (.fork (.fork (.fork (.fork (leaf 26941055115281) (leaf 35737416605713)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 757653760568577280690654298130) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (leaf 4325683)) (.fork (leaf 4358451) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685)))) (.fork (.fork (leaf 4358453) (leaf 65425170161703)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 4210999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 35737953558569) (leaf 66524816023607))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (.fork (leaf 70926620696633) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 35738356244527) (leaf 69823350956091)))) (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 70927023349823))))) (.fork (.fork (.fork (leaf 35738356260897) (leaf 35738356228129)) (.fork (leaf 35738222010401) (.fork (leaf 70922862567457) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 42336097181701) (.fork (leaf 46734143692805) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)) (.fork (leaf 44535388905541) (.fork (leaf 48933972287557) (leaf 51132995575877)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 47833655336967) (leaf 47834057990151)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 807196751205662003570263212038) (leaf 44535523123271))))) (.fork (.fork (.fork (leaf 52232641437767) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4342087) (leaf 48933166964745)))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923))))) (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4391243) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))))) (.fork (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 43435743043599) (.fork (leaf 52232104534031) (leaf 61028197556239))))) (.fork (.fork (.fork (leaf 52232104501263) (leaf 61028197523471)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 69826438225999) (leaf 4211023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4342095)) (.fork (leaf 44535523156041) (leaf 44535523155985))) (.fork (.fork (leaf 44535523123217) (leaf 44535388905489)) (.fork (leaf 831958574674898568059919335440) (.fork (leaf 4342097) (leaf 50033618231379))))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 48933972254741)) (.fork (leaf 64327672045589) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 66528305946709) (.fork (leaf 4342101) (leaf 846815668756404478286534066198)))))) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 66528440164439) (leaf 4211031)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 67626072629275) (leaf 51133398294605)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 861672762837928402911926845468) (leaf 4227421)) (.fork (leaf 4391261) (leaf 69825364451415))) (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 4366867))))) (.fork (.fork (.fork (leaf 124801482793059) (leaf 124801751228515)) (.fork (leaf 124801348558915) (.fork (leaf 124802288115811) (leaf 124801482776643)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (.fork (leaf 64328209031237) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 57731273269289) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 58830516477995) (leaf 59930564993069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 69826438324271)) (.fork (leaf 69826438291535) (leaf 69826438291503))) (.fork (.fork (leaf 69826438094895) (leaf 906244043975736062012593651758)) (.fork (leaf 4211055) (.fork (leaf 4334095) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 65428660183091) (leaf 63228563054643)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 921101138278638931019851006004) (.fork (leaf 4243829) (leaf 4325749)))))) (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377431)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 70927023808631) (leaf 66528440393785)) (.fork (leaf 66528440164409) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (leaf 69827243630683))) (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 4268551))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 69826975096895)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (leaf 4325759) (leaf 70927023808577)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4571523) (leaf 108311358775427)) (.fork (leaf 108311895646339) (.fork (leaf 83022322917507) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 84122371432583) (leaf 110510650499207)))) (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88520954880137) (leaf 101716168220809)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 88520417992841)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 99516339658901) (leaf 117108525703317)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)) (.fork (leaf 134704470073493) (.fork (leaf 4440469) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4522389) (leaf 4571541)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 101717107744919) (leaf 4407703)))))) (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 84122774184073)) (.fork (leaf 88520954912793) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010224360840251973481320841352) (leaf 123709622067353))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4571545)))) (.fork (.fork (leaf 87421711769627) (leaf 120407060602907)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (leaf 121506572230805))) (.fork (.fork (leaf 121508719730843) (leaf 87421577519247)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 123705863954585))))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123705863938201)) (.fork (leaf 123705863938193) (.fork (leaf 123705863905425) (leaf 123708011454617)))) (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 105015642808487)) (.fork (leaf 4407719) (.fork (leaf 4555175) (leaf 102816082665643)))) (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 131403384938639) (leaf 131404458745999))) (.fork (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (leaf 132503030833321)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 102816619602099)))))) (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 102816485367859) (.fork (leaf 133602810945587) (leaf 133602945163315)))) (.fork (.fork (leaf 101717107974323) (leaf 134702322327605)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756))))) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4571573) (leaf 101717107957911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802102669491) (leaf 105015642841143)) (.fork (leaf 105015642611767) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4522423)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 106115288703129)))) (.fork (.fork (leaf 101716973658265) (leaf 1089462195056333739223231561784)) (.fork (leaf 4473273) (.fork (leaf 138001260109979) (leaf 103916399665325)))))) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 105015911309487) (.fork (leaf 105015642808479) (leaf 1104319288916514748262704726078)))) (.fork (.fork (leaf 4489663) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517)))) (.fork (.fork (leaf 4473285) (leaf 4506053)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076506712518494186946630))) (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4587975) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977)))))) (.fork (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4489675)) (.fork (leaf 131406606491847) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807))))) (.fork (.fork (.fork (leaf 4407759) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 1153833264669805403740172337234)) (.fork (leaf 4407763) (leaf 121510330671253))) (.fork (.fork (leaf 121510330671189) (leaf 134704470204565)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)) (.fork (leaf 4473301) (.fork (leaf 122609976631447) (leaf 122609976631383)))) (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 123710025179351) (leaf 123709622509781)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385)))) (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 122610379350171))))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 123709890978005)))) (.fork (.fork (leaf 139103322218715) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 141304224555229)) (.fork (leaf 4424157) (leaf 4489693))) (.fork (.fork (leaf 4587997) (leaf 123710025195735)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 4522463) (leaf 4587999)))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 127008962797667) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 130307497681093) (leaf 134705544192197))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 128108608643239)) (.fork (leaf 127008828350631) (leaf 132506789404873))) (.fork (.fork (leaf 132506789388489) (leaf 136905372803273)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440340565946931072008296) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4588009) (leaf 138004750229731)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 4456943)) (.fork (leaf 4506095) (.fork (leaf 141303419363565) (leaf 141303419363561)))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (.fork (leaf 138005152948451) (leaf 138005018599603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (.fork (leaf 135805995245751) (leaf 4497955)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163771))))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 139105067245789) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261)))))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224686305) (.fork (leaf 141303956250849) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1138699) (.fork (leaf 1155085) (leaf 1171471))))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))))) (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2105473)))) (.fork (.fork (leaf 137998441078801) (leaf 99516070404121)) (.fork (leaf 137998977949721) (.fork (leaf 99517815234611) (leaf 117110135758901))))) (.fork (.fork (.fork (leaf 138000991215671) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1335307)))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 13422362635) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 9664225296) (leaf 109960827043856)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976)))))) (.fork (.fork (.fork (.fork (leaf 138548129792016) (leaf 1204259)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 1204291) (leaf 13422977096)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 16912638076) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 548899) (.fork (leaf 13422362659) (leaf 13423108168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (.fork (leaf 14362632278) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 138550143057966)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))))) (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 138550545711156) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846))))) (.fork (.fork (.fork (leaf 138550679928886) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 16912449603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16913031292) (leaf 113263120072776)) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (.fork (leaf 138551887888456) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 138552290541646) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2433035)))) (.fork (.fork (leaf 2433163) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))))) (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (.fork (leaf 2744331) (leaf 2793483)))) (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3530891))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3743883)) (.fork (leaf 3793035) (.fork (leaf 3940363) (leaf 3940491)))) (.fork (.fork (leaf 4071435) (leaf 4071563)) (.fork (leaf 4169739) (.fork (leaf 4169867) (leaf 19932512272))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20335165456) (leaf 21543125008)) (.fork (leaf 22482649104) (leaf 25301221392))) (.fork (.fork (leaf 27448705040) (leaf 28925100048)) (.fork (leaf 29461970960) (.fork (leaf 32280543248) (leaf 33354285072))))) (.fork (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2433171) (.fork (leaf 2531475) (leaf 2629779)))) (.fork (.fork (leaf 2728083) (leaf 3088531)) (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3580051)))))) (.fork (.fork (.fork (.fork (leaf 3596435) (leaf 3842195)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2482211) (leaf 2531363))))) (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2727971)))) (.fork (.fork (leaf 2744355) (leaf 3088419)) (.fork (leaf 3088547) (.fork (leaf 3285027) (leaf 3285155))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3350691) (leaf 3530915)) (.fork (leaf 3580067) (leaf 3596451))) (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4169763))))) (.fork (.fork (.fork (leaf 4169891) (leaf 18322145326)) (.fork (leaf 19127451694) (.fork (leaf 19932758062) (leaf 21543370798)))) (.fork (.fork (leaf 22080241710) (leaf 25301467182)) (.fork (leaf 26912079918) (.fork (leaf 27448950830) (leaf 29462216750)))))) (.fork (.fork (.fork (.fork (leaf 30670176302) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 34159837230) (leaf 18322194484)))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22348726324))))) (.fork (.fork (.fork (leaf 22482944052) (leaf 25301516340)) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 28925394996)))) (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 20335476790))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22482960438) (leaf 25301532726))) (.fork (.fork (leaf 26912145462) (leaf 30670241846)) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 34159902774))))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243)))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363)))))) (.fork (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 2793539) (.fork (leaf 2809923) (leaf 3088451)))) (.fork (.fork (leaf 3088579) (leaf 3137603)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3350595))))) (.fork (.fork (.fork (leaf 3350723) (leaf 3530819)) (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3743939)))) (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4169795)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4169923) (leaf 18322358344)) (.fork (leaf 19932971080) (leaf 20335624264))) (.fork (.fork (leaf 20738277448) (leaf 21543583816)) (.fork (leaf 22080454728) (.fork (leaf 22348890184) (leaf 22483107912))))) (.fork (.fork (.fork (leaf 25301680200) (leaf 25704333384)) (.fork (leaf 26912292936) (.fork (leaf 27449163848) (leaf 28925558856)))) (.fork (.fork (leaf 29462429768) (leaf 32281002056)) (.fork (leaf 33354743880) (.fork (leaf 34160050248) (leaf 18322407502)))))) (.fork (.fork (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 20738326606) (.fork (leaf 21543632974) (leaf 22080503886)))) (.fork (.fork (leaf 22348939342) (leaf 25301729358)) (.fork (leaf 26912342094) (.fork (leaf 27449213006) (leaf 28925608014))))) (.fork (.fork (.fork (leaf 29462478926) (leaf 31475744846)) (.fork (leaf 32281051214) (.fork (leaf 33354793038) (leaf 34160099406)))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 22483206228))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301778516) (leaf 25704431700)) (.fork (leaf 26912391252) (.fork (leaf 27449262164) (leaf 29328310356)))) (.fork (.fork (leaf 29462528084) (leaf 32281100372)) (.fork (leaf 33354842196) (.fork (leaf 34160148564) (leaf 18322473046))))) (.fork (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 22080569430) (.fork (leaf 26912407638) (leaf 28925673558)))) (.fork (.fork (leaf 33354858582) (leaf 34160164950)) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20201832572)))))) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 20872921212) (.fork (leaf 21544009852) (leaf 22080880764)))) (.fork (.fork (leaf 22349316220) (leaf 22483533948)) (.fork (leaf 23020404860) (.fork (leaf 25302106236) (leaf 25704759420))))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 29462855804)))) (.fork (.fork (leaf 30670815356) (leaf 31073468540)) (.fork (leaf 31610339452) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,1862084285640941804983915515910,337644682622688423273183280481670402066,26611551472501694385986224773140501,20771574467875787060727238515757079,43974660955555465882030788471492633,180786690887054981592196098807461842970,43567507215594198805125342282715168,180786690887057399296261342489443831842,32886730854116157514563312765433374896712696565800,4496476306026850073976747790377,40161567950068951842328705229721644,249914984625695158228618696732784169005,22068687851214777970012097658523705,43567269502090665129625028923592763,17525824332698954829484502415052863,196739373710084838569004015051107209280,4753999269073820604872522731585,142012026946,3169205089899514502266808700995,139864739908,140940972102,145237708871,110339657801,337644682622678749505226878858565652555,271179793743935201530920368754601496652,42269670743487100654289191162679374,26449559607646075569163022626820177,2951377208353343733151826251858,149531234387,129667010644,146314006613,139865002070,212692057483959033993285391561339703383,133428187225,129667797083,146311647324,42918648374063510722972253082226782,3288099320137791868688260272223,3288099321908733349556975439968,3268289863133344097525284802657,304675872088281061843701858,303083537579696611855188474320744878179,2341300881777161219535163002824500014649444,35537218121318102752085457021636731,212692057929625910616795628322530791554,6154882267793533346930356730734165266135311712500276596869,35537218114064400260445069748408454,25680516146477993529498,162180745131974368052331511499049046204,149555675439298849851621154694898651412,168166896007538530054252413313636372783,42838212047354374015095657042874672,1838055603244465723838141999768489112846664452539050743530815620594540214474608946,206045106109543777467506054760994902324,25962752021863400093065534578921783,19229546761166655046053559698624825,1644360053834124851057981014944967000494394,196739374185455023761037313553412002108,203564747058076402256675892848233938914178992705351526889990225149609702953278,1667562602381356642145921222161182655343480267220489419679178086484382561375195466,1786180744726305412669454724708606772810454132906835669082436370659186218037776754,2177964678688214697677821434983189379027315,8544958633396888226468695650307589560920454421363294442971229394629148923338437731957361451569528,1667562602381356642145921222161182655343578283164644357336620587129422024596885882,119868560647597288833059581190035766872522506712449032684420809378743736664601264706916792,26936109646286007343011323707789753,220668399459944399538034935507264639420,43162096766047774152942870219264445,13660754372622380168847823815550031845594483165456474597514428841024105891503167082947,24989711368122979023220606944547305,8044242934375358383066515573596233396669975591874339623842109053677405218014539325002280387842545,4115825247986376791744670955274531661495190046431738956029578533778581427172493351876107741752872139046264894865402860031]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 677625966511516435931936733406473700833993531647082835005799998129052206406784124907421752025364761164910187227543025361410141241819236306599535098509918880675399090005184206058301406607400271422592368102861522604555128971671019354596195338089403387528334838555226908578994720422385659725904305533824420500538511388393659335074678844663444994038983794471033212806864039983350905279047433597876749310944898771590703268587233448918841117290251949663697695427831714400398650281154206217910374667688037580716659381237844459923912879884019786636370953259156400561228222036999193336722235010596763886865132938885290255773459112232243418464626525697452836487089312515002426310051151604888675276593693451318026390188388159123480915529302968080955633176285133256621715802051434856986461370644517438503480758790264238159983528133214666607512827085018539092648041397390808439093724299589333091549712998399304449610382010511464430621231785492889454093180060743943353174377180320404355212671631565686634350612161306629170745063125939653160126122261055317392869853885260377430856099670624716536680811984978740426040635139922065521029949996731597383195348906997615866069573053613810779208434477078463901489364126637508269366377940966881946962134368564575641449634368030286411389074255498508789737029964997771676230983886089917403442627047693572805365273160688906296169031417268261149832790843910411047005023703060864191534134236467350502346916250372085803243006184800464923511076356842567810793918535304733284910386241432055670665854079191055543160389897211989019994627540885323911218985992634378794221761465343481900049190567285115221757358238774790886207215142068317414158572823174287780716212444587136134335961429516793901546166256210658308429823780557163645059886510942264955248131343588481886246987126205736791664742498299706025549344639086391022178527931619380759933321224013490433574681968248751212005779764973029227841169242487358206296008905514915944016750723898941641810320322681900331011469944293831450082535763753058109608953296315727490784570411194019479992900448491202169033774762229752500732243831721551175851516645769033571557509137065744068009286381698775151478017879016041449851124305746160029459604794323664479028825701320129107550759193681647386149875024014749433230448091033251805656682000603496535111815438358694993600763928724111732189366505800088403044971204872243040956946399447652370685328525131098935103470318998373995487976602039953577900199613961215536942767504020399393960477677216532748827645102760207551198018889454408860641769219198193835237740775393520855004902855627853265227966348656493694543230175854549075017248226832935939658475508416334676807505692817632171341279312829779935634659052145207515488684991167078267404143586400023820409703680299891789808179359054699830623349688678192810428466717710190361820699958398011165523279280748470839307332287120353793000047245035056414872981875119500374763347532391981489536144488375417502478825224922133941981215168579967941437896632578123022713280370028550302679789506245865754077644413239821874440278185524950529743504971234906039185911803034349932274643806854806)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [751328401830199965595201289394025873053751355124290136,43242750948432238402841872903017050,180786690857339584946068513693184037467,271180037251692689122488069898568995555,337644439144637868223602263186231661285,3723878398533908730527130325741,265862476172014914599720371986606068462,4753999269073712500876392764143,2911758290802637286683556647668,2341300877963929563555027474510490168103669,4575694797429831507103958143736,38944454997077333360948870497735419,25962752089563983969351706162402046,271180767438245461506337321580575331072,298013900074974565414904624906498270566680221401330222482272340112551604527592236005252688309392465123782629712302851,36228049582529786668942772312092769805298524384231958995777654879368508555494484587732040808431022203891569758981,289791500822561956476607493682885169926,2341300881777161219535163002771723456516871,34887794776707811614253449079100169,25962752089563983807211123655054091,22068687848796335998934887491474190,3961659608259324773984574608149,42594189297145527381072347183256343,35374632025900666463176820036080409,487103097633259052834498305780437666576614059545738941324945625890,212692057483966287548203083734434747175,329669314529129430118844100839923421993,12163081967999850467232312912955297017197726548513150997294,152295375955962025473601094956496066521617003536054832081816342020828813520578311228359396114133259055,329669314529127012267078770800868201264,200727545010123037155373195676716569393,1644360053834124851059899494347431228150578,41945152189828673927506035142103859,27099339509208760423651869536490293,24016036850396227171037260188619577,171281835018777947890390759496105338289364549273541499915551675449831970169823401456024664353356024616333046039222658242625770298,2733473160643470340087429075771,999813279286761791826310117152228161210990778504024894,218009618434841479800169116966624727872,200727545010068633427437175704557556546,150108125231179013549228592729378445156263834105161619645390571414418860521378935305135882937110205252,2373977959347879584934389398718513078211399,26611551472501694331934218119287624,35537218114064400044272287634625354,2674044785497858175912212894539,24502874109260193320881697697502029,41216362196644038415060470910030670,24015571422417713554258430401975121,26936099741556029352577140663915349,30506011848043777960030392468935511,296780181959908141976056238491507217014018509029344316528332273753877950343576996889162803443627310242915499464823643,180786690887057403723516010550748517212,32453915510862602248077773164024670,25962752096817538833002882751959905,42837340469862738669863241236419432,5268800961895575607762986799978,43486615319706200879726026239841133,149834718890593073605646622642134581837216545121779244284854415007725039211523381661817051526021092210,150928344252984579567832873755693392519893129837225850503067300310930015711123069623428808114532619123,45110475893359959425771834543510391,45434994447018386152554990564086648,138791064441,138791326586,138792375163,138791195516,138790802301,138791850878,138791981951,138792113024,138793161601,138793685890,41944676733798531495709248820712323,41944914447302065171209562179834756,5120248157181329974775091893125,139864937350,139865527176,139865789321,139867100042,42269195287456958222492404841288587,42269433000960491897992718200411020,145237447565,145236661134,145236923279,145237971856,145238758289,145238889362,145239282579,147920874506396001624856090502260823790910664674268407208964800808008907522179559381912369760087151508,147920874506407938171820683193406663142532521869747683402981865727116330337223927728996477496125920149,146310599574,149014499868787507587042341615819634473587249389715013427177686111213884021779247343524126348598678424,44218049870799285927118155486925721,140937761691,140938351516,140939400093,42593713841115384949275560861864862,142011306911,142012093344,142012289953,142013141922,42918232394773811676058716882441123,42918707850803954107855503203832740,143087145893,143086883750,143085048743,143084983209,143085179818,143085573035,143086818220,143087014829,143087080366,143087276975,43242988661935772078342186262139824,144158790577,144159314867,144159577012,147384472501,147385390006,147386438583,147386045368,147385914297,147384341434,147385521083,147387093948,148457952189,148461097918,148459787199,148459656128,148461032385,151201750593570519511414843842937255838940418820608225863603456717623837020978623266747639525621732290,44867086978116139380684467528078275,149531694020,149534315461,152295375955973962020565687647641905873238860731534108275833406939936236335622679575443503850172027846,150605697991,150606615496,150605435849,150605566922,153389001318353531435787346070054877204293588251501438300029227324033790020177999189971152702644786123,153389001318365467982751938761200716555915445446980714494046292243141212835222367537055260438683554764,42269848960903835281478738002482125,42594367514562262008261894023058382,43243404621879115461828206064210895,43567923175537542188611362084787152,42513475589652959781402306807206865,115655492768076770837170861059892188114,42269611266746657269405941041075155,167492788613715547790515867301322298324,44217990394058842542234905365320661,25963197756440607443559670334100438,110464205844495874663272704732478414928827413813897612763947864847753022534142632304007697500521731031,111011018525692622412255457435901592303485333332221166043133713698530408491384453611029474235402785752,26936753373896771997326899487871961,1043787222233532556614377466748816415053177450217968731225157766672243578339811891621785553083102390227930,26936753365434291260024493385880539,2931520601028285667213412930524,37159692081219339868212979138925533,32291636424574613711617968346076126,3169281252668908119266956415967,3169281252668872081673844429792,2614616409171798506208734876641,2852329912262680086762054226914,4417277155666058993050818909155,3723878398533908730527935632356,3723878398533872701730916668389,3723878398533908756916214698982,3723869935610413541557664486375,3723878398533908756920510714856,2674044787859293618926168249321,3624823851102008771389601289194,216680227991626147812073671582868935659,4753961791930654664802058638316,4753999269073784576075503768557,4516285764802221305012859180014,4516285765982939033117443494895,4516285765982939033116906623984,3307908780684068547398021354481,3307908780684086572792720856050,216680227991626147811965585191812043763,4357848780225334956892926252020,3723878398533908756920509666293,2931567749578026538715247285238,2931509719957967308410813944823,3248480404358026903089242706936,3248480404358026903088705836025,2753243933792595895187973280762,3327718239459457803827758502907,4516285765982812925730270483452,4516285765982939033117445460989,4575694797429831507103957062654,4516266421989107470946063881215]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1636625186405118953715227225478076777433784048139860817824547620332534718734095173187937171668767475914865293199399656079631639125940822778406553460865754256332744788007892486027734932407891918003677911296960538917454159510212751842704560586140137217556394953185780705858015067379954566870994162874484802896138246742676914448395545635756041511602641168921960983854110934047537458211198176789319169045806917247033829828006248157263542513349906552725416827107359377365811885423490194703162028576337505873972875626887824706961576432042363368247194607121553626318872468575386966310597009676015229721773408883263955131252630541459643675537642366205635417047596863293609789965919481251231927492175614613192830774309054736584509098754815008191027247031829742730845095988090585009053861431606363238882689031484370547927722175345702429266441037247008035001706542186560845293323481525429234203294084842265759955760376605033547469667033508701424026668309200122607337980194274171672731926582960759985098940762320303712388714380327694093672586982564228747044017649012070775255646566701747489964418926699730407272973706038431338474872451810480264616021879668800891894802403353804813814432676953163545526816745584984574070447516989510035858242368889825393883131531843356365242538166525229582067035284967157429396968314394581184732096866525168024648789370699748273497962791876521849912130463021173293295843857064926839454385169782491012100932888109980386872209195366802437335067163164635597069655285553304258403232201012569398792901030830879543428043275017367725540747306374156682622689215416606599702748038824951799623457600782518178105045375124847744296561838859611948878882532829028793848477414544602656106133792923197436712607900273753957136917145092308407153472108807943641230033013429789160877051751076101857362995677676836441024732984043904516633008528755145336192676716917416005318988133660551619817016162396954669464503020272865471542529260067218673792557050012330287818185965711986407296085057821235917926363396287958528589340458101683919624243125196130338601532448036178251451630188708564810213891606927199194429504427191104469623603078688105483067726242585699005242836670615591167244286532342451970521781571557396142095730269031122349913121783422975028703129893243675157091002870769821772590346813047762136909586190080289169643637585216876193977125594466587083260133920430679570719260198115491211114033117280604943939082066849512821199727146505131216757904771773204372495908330113270909131901174318847427015844561357329020975888982877419778686073735921320419582963010139244653472702847808336938225823931299652688487703862824886278448363343280005169214060594622856077479750022661038187332073359021326672641409259772424325278092613963576402216349474005531952591128262842845397112234442900408926924035328740363906900553799908953949326453530203270484511769729734908716008713142563200341402668189052935785619190247415749654932227974068191615643192927841866772852264061743772255620329839117501522099767708987784312144370048747814327728406251339848987282289818969413228880461373089941283750708800806511112136098937670792360604392205998268399278068322357162678280320804639299004369811231588034660320980259736654394617820522962027698610227300745723410834286038421296620101523111882450131632461954176650875672322747103123534446028000790851817024926879363264732961169924656196743513364953308818776062708492760185946806083121841847804494632186108911123834400414165712930501299845034165143943057430240899546628028676762633613508275782429171295474993292951007303571902393409392994355666367621528001951897025663713540799670109130113316961935442963371315872522055796314579346543107415529372047299640473580151685807125355798937093901)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3288099321908733349558586053633,3288099321908679299764377228290,4753999269073820613670764811267,4753999269073820613670763238404,4575714142308998702819847902214,4753999269073820613668615754759,4892646137688395506226247963656,3446574990340905884941785371657,4714380351523042100809141457930,4734189810298395324043813131275,4833217761362263787724288037900,3684259480983130226464554357773,2733473164185245202239662986254,2733473164185317266431576445967,3169281252668908119269104423952,3307908780684086572791647114257,3307908780684086572792722691090,2674006099871630507778622297107,2931567749578026538715785073685,3248480404358026903089244673048,3248461060364195340917863093273,3248480403177309174984658392090,3248480404357900795702069695515,4476666848432160529054062220317,24014927634359034497631122274653215,3307929330356966659838521578528,2931530272877618485211369182241,24015403004544226530929624579445794,36997502145959059064354061806736419,25962752096817538851015082238055460,59459674890208201036099136939375703364598566099826459122177062,30506011848043777960030395153749032,4549711394572603867728902718383357571207631914,26611551472501989533895802172478510,26611551472501989515868194491077679,35374939035030261663501614721930289,3211666669366701461346791100682493295813825587,12163171757179683133445531437323056686694169370967317845044,354244615838900883189965544579389297718,3307948677597569300769808782391,38944771949623418457329287430149177,24015403025096113002293316307948604,34238985495089327314007140776121405,285803330275256584802972368094839116862,26936753373896771997313699174061125,25513157721147634890832986995585722050992880147189117816738892,4516285767311230720409044390991,265863855375867962913309200399693517904,372203474579307724337596985681841820754,3479275619725248328983523385117586881175983188,38944762012251852933385782236812375,38944762046103104066194100110496858,212690516020761455292052988652118086748,353584951541336113086410922290035364958,38944762012252443301271329315492959,26611719851689850257485671195481185,1227449298895664089889520339152013863643348905942517646470903042297733933228943255070147808119383318959202,3961659608259324773984574411877,1229685761893847007943405123358164946870308262348024568296249952300423680723813183227545405881658256757862,30506011840787713978897221459547239,106066052055253374378616006709090222466923001871917217854329961,1256562698799980658470094430724986278207768008314840362715049821511989183177975114572115935800917542147180,253903155390880393487528392235268412525,38944762046103104012139907586724974,37484091789007808107531414598554736,307072032922867508349105476205824906354,36228104642179705540878589717400442775681594953589925648476449487729161396497223246855706680444761883712229053556,25962752096817538851017283140588664,26611383109028836191610010159289468,24015403015424558907461287151801469,26286993318060046824709804441834622,34888101768912445249923409650324607,265862475865002155865607695309296112768,45369000920445502894366328900774775787651844421086697160705796378948008498781035120157685446843864505909263162379631815922817,8141586134879372922817173994998779313848241154857617167494,34887626399937359663633959152489607,4516285765982921018718397142153,3288099320875715681430851163274,43486476661956663344217073532376203,546329209146527119363031338019925927466867626897704960066429490318,36228141338158108261461714259949638753818929204523231727310874789479760835762437957104219600566488059059768497296,27748545081548683731161803732522132,180786690887019922300633359198328099990,2931567749430452586125570872474,10073585761434594937856992355870311778046586082178134666296770075860692129821896952640035164258886924235805855,3724022261739514582722183697568,2441329869414191637638606731905995075142227451471112825943535403200561562155517389796951810883774803057051290267736446114,30506011840789780518643240049317027,26449272401930183902095359579624613,337644682622678750243096641806947718310,212690516020836418285482280756957942951,108163253709872121097190618865302575331717933470889,2931567750906282192812317611178,265862475864986437616253205729169937580,3248480404210543035688134415533,180786690857339584945564070951157765294,22068687851214777970012093631698095,3248480403915305045320213468337,1742442458415276322546730454003616658527414,1742442458415276285070030045950112242635963,348928272010818129802198241841128772797,329669314529127008725411999445253887167,329669314647975300667699457731209991364,26611393006504373730557868005102789,11330096293040006539402480719477573655202960582,3114393154319847559569623827010099400595163079416817489096,26449272401930183902095358774318281,1595459959802725429652189596414422045134519129371415755,312386591928603608975061063572763907277,38944762012252443247225932884710606,3248480404358008888690196354256,1030085803425866628615685379283,147926214539186372163094336203023326549989824035264401578874346211625611834117900520121590297814734036,138253991962742876746046859520825103574,150108125231179013549228592729378539522660191697963387017485466439663333497941934036545000498662577368,353588683574009687255113186076496532700,2431223252419248229515640710695463083945274584526762811966047028568193462639874352064443641901401299695052118761102480605,354245183993966258135752028319805183199,218001829662727834747198721987784578272,26449272401930184010181749831210209,34888101785837554388561591849424098,289791500574969112473386972039515608291,289791500574969112473386983034631886052,289791500535351403996074101564446774502,1227446017151738461464680524759292083028829367558226764503500549452438985135101769736197403850240157652200,79197345001,180786690877151461277913056608269047024,2765985240045132897769147393483157471630579,25962128096455789640779783964759285,285803329829580036330057194135986017527,36997502145959058812132676432303352,24015403000916416018380015402783994,329669314647975300667573350337057658109,153389001318357013973400199063108676527515447786859641154661067599174934461070410508048616629362332927,25962752096817538851017280993006850,212686865177196978851373818865549481219,200727545634048443732645679314963469573,181245383063859461870383145730450198027520330601736,993845963730354090201080174089524756296421469681980681,25962752096817538850997489246409995,30506011840789780536655439535543564,3169205089899388377286107469070,27098557110553816461373319265326354,1644360053833817841928238240636792017687827,3723877189608053087101741962517,24016086405474498940258565040117015,24015403015424706445376282910922010,36228049569091318015627162431041371679087061400838341641071005746205189440620504924868786325460592503669643121948,291120891097433160043116065561255810336,2700651024622568841397317967286723029669157,1287202962679106736687261877917840783126101621098419495,24014927634359181999515119844037929,25962752021862366931282223063635244,212690516020836410021160769758677701933,26936109645077081469344695127151918,30506011848043777401511467148940592,24015571421209230582608956893566258,30506011848043778176200975827375411,24014927625896258540359344638301493,24015095995414188626730668753360182,4152127990820226573958276153550868164364326363594021326639509989856568,25962742186043669632272908510729529,24015016763624011405781651561878843,353584951561122601090581810463697343805,25962752089563983933305310782461246,26611551472501694331934220267066690,289786957275600183955413381805773591876,350936555684355638941192705867319153990,26936099727048771907200412662764872,24015403004542750683297541253535050,24014927634358739277657348667315531,24014927634359919941346655232824652,24502874167286566609022247913329998,24014897915335315691232747059418448,24014917721167018437698118224188753,181245382982185712283525437601411127642498677511506,25962752096817538760938691644265812,212690516010925636152086164764332397909,10544455382109076673905891772342315600013887060792345630038,351586159847331051444157930458828608855,36829570071708913581438885091043614348987567368117608020701199985274644966897397319101349680584210731437142414682,2552298233192830501353602997900613206754008401302514093703615335346831523698965656134717365491974814930595175429660841307,354245183993957793293813470082250151261,36997502145959058920225662143010143,359053624936848659371365731,455767690506018993347859815,2703702151933648721566110946664,26611551472500956462171267321206121,1780489311876988443020055408184590803425404191712395471049766739897528430742121932224423105900,214360947285275220172391731903328489039793179674867235519994943924366903314635539565614448,167502038204720104756529083238304879986,1756044880160974603652233216040001174329110628775870217900554038226970496561732505218987431287,25962752021862366931282220647486841,28315135193648142646317009315632507,329669314529127012267511177946068424061,22068687851210498055109441380160894,30506001937269170889537466087019903,36997412994932974555168432090944896,181245383063859461870531700954049100557894309811585,2931588303825807262225699214722,40242836246231619959596413208761732,269412849394183482057630422354510742272736904391792008,4422369330524029463172796942167091623157538601571404766153707218351118606057739584761069343735362521697195401,2901971893439053865579837921443282954589579,112497825749077833014131803464053098886557636612058702289573261,38944762031595994230822947792098703,30506011840789780536695022758958480,24014927624687332720740317417149842,24015571418791378817263514471896467,38944762012252295673268945161786772,116933333969600480352173641170382078465030152787349,3169272790188170816862733473175,289792230989302851790598324310127547800,329668097535028352350492895297073059225,271180036964461581656105927390750479771,196734181581587359190634474882099352988,24015403025097441311990608369849757,329669314529127012267511116365095769503,271180036964461581656322212317681587617,271180767418438420582623331999615292834,38944762012252443103079945596605859,1595459957349382108992000183049648198050710214917854628,10055237772507041443725092833837135318808862286316353203301944231905668257493529597955950187138661184415307174,1256562698799952134495870147412125456339805386402672042774652962680987969674265214100409628278229152404903,14274088619335996136739944808491782799710492074,3248500955949368384789242484140,329669071140206931710737561194981758384,30506011840787713996911622384948657,957917871879097844684758795216991301447990069074073012,24015571384941455868053897580418486,265865153450081387399248813215248291257,34888101777375073651259213396514234,10544766670267242479504170262067411754391035626378985215421,2441329870165725266366525320158668618769149350422680462153528285925451782840450606755298249132786654690867078842604950974,1287173729880888031628355847537465694420076426522203584,265862475835275876673440246468148991426,271180036974392908297564157524103140803,271180036954558061341822885191557486022,33103021987555305858152680596968904,271179956003212031039557772898600752585,24015403025097441221909818387502539,212690516010925636151978058582066206156,354244615838900884223001227105633670605,5659251083206894017673158991065435443136231313038034322704941108427665671167921810501353388594490792602074126965750732242,24015571384942784033627204668397011,25962762000337853134059480454010324,35537218121317955232211248051066326,4753999269073820598275452966360,212690516010925636151978054180261369306,30506011848043777960030401059362267,74706864842201158154857041444551176177505606754435109602404152673678408534841747504651182934073490638499347535327,42269383506330724808859309045880290,30506011848043777960023795399169507,42269383506330724898931301593290212,136649414117,271180037271470711399096540311254210023,1617090934604280951630382024084050654893553,200727545178482882498184913062997464562,359086538053597608091555319,42269383501496202284133504157652475,1238644740862529695837510400761342772922560438486637800776451869714850269597537014308174554800557039654396,247184280888321138554646978382573131297351618254366919309634347835986328957955484707558909,127415432401554267164840999358986378790671075466060636135883516439482858634526957168685767550470034942,484814970777868088527394303]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 32364355350528194529480316170278232350390942500263732453372101720897149681667546698574143051770409430037261903482138026913063171915712121091958997406201918327868560426543628333858555788496397987338569770882098818892456607606407231382267931455058352897556325454119978889860709249267512403770924804130318976316412843358864711613061174914418074365112252365786949709484245113822075195558155912753237603318264951618606728421518219871351220704725278929624905821032655497589437585720576038285334962850018488030770849299910746686852930632362656363314558434513165998373679863247391558664015687486941727096336846456856384382664091923640652175553459591644074444655320314115909432294999039454359057802851634664835331632083808054284721333012641471207267264439929707735618427116282841269869791846311328055930758387063791370032396182739156381841304735895178633237715098034166180801475850602006611532042045271916334232770360181607136027912775470113271918803945287475437267639344257676257516563949010664084392346728738604372114903233616154456699074155275304734930364477606952078948873898625623687565388754386179710219056590031914301049729931354522495121531245588345990365786047411670820314837010650517702673354273371699651655180375329512915253005256255586602710917432270581331737288043332624871430046771888207453450687110848886222043055739281229717752112657710990333995453921311069030939248323075204696966455250587808245284955365294534836912327261952648130376838202251300680942764511164950262427159189930934287673725453496703092643717516379023092024872481134644242503445018279758214472324883018969546389394634170799758805420864596793113886269760873975605817371528678038624611650541512852274670204738326112322395269742800501718545176020488756930808932078498290210645372393055430861241146717783754529453495645958831115459534956033879088452720239264118201910857887142827617809297415317209552302715956150942173696496607422390967390545043211080541804794459242686404549955027823036016233549608904728121649536328575514070052385023331660315238680735829575318886864422946508483367719172606250368891494416974709903296298900217195723674122874455390838936125916503582240495939077259991685803519667705762177403513022498927691182715053347056906818682845957915834477144360591358457522429478868297645925722561937997579897693579597930240330090893034773210453378111847897520575161825505422083167759172169358712648762032263065816860866294228144700191549112044825225457434204804442076864141044243643515257763083899367050364656178507527994995432218603666274674374442378567180737028310377933702426249461576124363329176518805096557907586104183410546270627553685897205478837803511899102033079943761488224629348247946174109748452795373747217153285206763671173600365067277857073431716029806868587587255851833648107333582195684319089743166244327433217043302955008076182875156208241653271990388637793723508204289307572496870567196309905116165886319003161076877589468270940207671890080672708596779396865383850868136685496571267144863988842218161336952667976627739300546399791660024645004516529726575815880649361183201191559155530487122683180669569678279002297352279064522126180978076723565932575160588722943138920874444755724970664274796787804154034602287809840859698169494583054194221477286360148977370618912409780572532382902901732893236495238246806823675467902033359604262986262842465586232976749863080571210481189808228199332799409955909374238331517884725986139636452992094694038479563182633229484211568672244855113451207868827805563625901423842815929072825673458592808417298245854876986895266871345665974570663507679306934185856594843360336673659883185547270745200501044180477343801658591027388095869983562278076920156947705623822968498418939644090476243331184004121891315561882114398517401946157609757752612011448329803310958674279334594533045494711853007838680839137074331327604602403044302547257995121604341063467505955027638111201697036955727371790764290063630907634588468675714073959940951097959542609951300233604589275757568393289093557298522820376786989129812702000729611637885810)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [21905774882800077508576728058009089,23853123972658047252902510973785602,21905457970150020451226353882207747,203386325559850936588295129537867519492,203381133114390030497484927101755823621,36835133924360283479665662222243334,25963197755239945819331059543709195,3169281252668745956693143197196,2931508511770089520916028691981,25963197755239945819309065552827918,25962752096817538851015081432749584,3723877189607836879129082041873,30994037522091017821621812698256914,5199430377267353556949168985619,5189555874714732338171133433364,5159816296010221388152397010453,5318272621038750063339484911126,5278658539781617894542712935959,22068687852418981315028874801878552,2931588308253061875310080955930,2931508511032147689380639905307,24015571384941455814010702051972637,24015403025097441167866622859056670,24015571384942783979584009139951135,197398795728060430382278419822793561632,26611719832346299201820073306658337,14117468280552814810171017594803746,265863855375866753692341680591165986339,36228141342640605482590799802859160659036786777886869683444638380753497809901529531226752159796915905645095523876,298013900074974565141431485828368539290438167356512953405279659795838187596993250380989956811767540360646434010273319,32887310717063413337113088666322112093838343509547,122047519106602082881585457265569086092315010897454,13731926382360396385415947527518626607452636124319827105327,217344886703733940025324025392209414080395916579651321824637727785725860296710739818812977,43829788191502278694450,55635704398676391728691,26773830569670458164952863059580470,43162017529416284924488251405866551,41945072953197184699051416328705592,3169280052007283877461758481977,993845969037969559076463646693601009167681156938831419,14274088619337862673033919497624092194050938428,4753999269073820613670762747455,3169280043742926342063968491078,24989711405600417246976269611570762,329669314529127011234061102679575762513,9926801850010796443936416158087384488990589653034900890192404910239115741453304589972003242904894548652168786,25962752021863399894898354881599059,24015571384942783979584009139689044,4753995644657599039016400852566,30506011840787713942842038577436247,271180036964461581656322210144965105241,30506011848043777960028198278010459,180786690877146625574130155349543753308,180786690887057399443330880924664698461,999833005276894003836501435680462621313488505133962850,271179956122054274810954279288916678244,37159692092101738279995128829875813,4714380351523042100796253967974,36672854840491326939714692990801511,4422376055500823922688029733709763676565710095160537617421381529051874322274194244043917530361043310868534888,548803360338641902025304874701703126552236822093918129786775758846153165911787876143525818608464095712873,39593719901079664444592429204674155,2177945402042579981707936028535229224818285,303081509101033622453000683732127028846,24578763345994595823635576010274083184781541858993545551835199857920371101178894831167384547090901825064747913264269132614083934368667248,153389001318365467982751941474967353140854423057117276537117859666827783015612051561318665226167621234,36997413005813306931700094663300723,1481004571746467187767210688394810408146551,30506011848043778176238358954808953,350923493198474048044319940170211464835,32291804823107943934244923040175748,4516285765540217175348414256774,212690516010925636151815924593944467079,24015403004543193477223899436586634,343610791872621557239770770623390914187,116933333969616434252208668891460359412122296522380,23853123972658047252902511779092109,2341268975356205881830385299460412090521234,343610791872621556206735088097146541716,329668097535028352202810854116779628182,4516285765835365080527230211739,30506011848043777960028193713591964,38944762046103104012139896580642461,329669071140206931710863664183571388062,25962742186043669650285107191518880,1595404420867097256681728889255074673556724579534214820,271180036964486970131641859677476361895,271180037251692689122488069902330762921,22149460978615287249293143823652524,44707944951655254295409934103257649139402324853561279052864909229192805372093050261038116324713303847378507096107655289214640,25962742118342052648240021454493362,116933333969617100732574493059120497116948065425075,26611551472500808888218682208196279,311559842900674065392835398858710553124793485105596175549260436381980962797436296315845522320152083685817114112923320,16588256289074874583468252068391082230601645975458690666407192242400473821408516778791726406014653,1666142772828292549905123092986169907058366,135344182838905619606678795387480340291751797642111711893533684740259100591827516170461276728243361471,291120647708510662520489239448689252036,30506001937267399695855022266554054,2373971310124390039708249346692825772103367,30506001937269170889530869017253576,2528837918082034193827315829247920204092842655337861663283865505778083887774437458597582554697415546447954804943339079534459723290314,291120647708517916223070978194240378571,24989711411647997950219589423765198,40288013329350044784338,13069553010992042246355860416995210182237063697913593566934,2297891170954439507351533885146,44715231907040337172187,150108125231182496086841445722432244479485693640519822500022411689560004962271346623213346863827752671,167499928754838755050949580065713985251,13651274114683623220175097222407948073022927257218293107730010031644921698460136022510153536476902,190364379786527528689797573576860951731489330009831,38944762031595994212790944479876840,999833005276894003836501435679252957587954587209406186,30506011848043777960028189687060203,2198832996892690588942999852783,11330145295695090796410666288185233365271647984,43161977915334437496500294198073073,45600675622578395649781,36997254528935653899748888864331510,37970849813664483375029323817424632,271180037251692689122488069902327092985,4753999269073784573876480513786,3248480404210434936088977512188,180786690887019920234345788377034659582,149835119494099620347745485687540543400327273324039520589779139203401981441264710157334575414434174719,289791500822561956476607513468725761792,204715715834702797636837746145348458245,3479275619725654016804185228305548730739824390,555406625929409567760572181243700776638215,2441329869414191639878898687234038806382452779955599464807086456574282965103568039858191851597587810459972640766251079440,47371563053654512604947,213350911039757357404988684168257967896,2941454345225658593522458629914,10005052861550576072360632763586792032583479489544934528796,117293223019939310667490138593108784160215018870557,38782482925964454350436335895680808,30506011848043778176200983613019949,13470597561010530152096801158393719520183654190,1742442458415276322546730273846432054679344,203391599669690787708135267567518455602,1390305495964035704785438057347801234495408788336173290737111882413510894833316950241265205387745158397443469764494831632946714893983997398980417,87987705036732405075616722197387228625768682339287801393223492,253903155390880393487114028083395925829,6154885262410789754812506545413178521960051613177848862536,19554471368832030211571950102779723,271179956003210821818590253090073220946,140912285378089370295122160470866696022,1742413216129535827942987600022225860990807,33103031854804450847416890883315544,2248360270018290800717692245851,30506011848043777960023798083983200,167497332071614554076065851949775329122,33103031852386599208192030580414308,517862649830238392512015400566633918328763585080170341,14274088619338024991769347297057752874228422509,388071239078751689385285487,204715715884220399208198896354941769584,310729505017239700767381361,253903155390880393487114028084201232244,4422369330524029463172796942167091623157646456167614384603740265806189327596588678183382296727505706275673973,353584464723875827563219733036420634487,3179084428597937832759425865592,2703769857682865580741826779002,8438462922218652144573797151905660,447606166977493778865904774844036875926437226553291232565182699391,2373971310124419751478118015423057409513348,167497332031996843532411393868174727046,1592496034794554051783409808401110114835668972166256519,2436540451517046901664355391370,8438462922218652144573797151905675,3169281252668854067275066939278,3248457433439234608620227499920,3723877189608053087095567914899,24015571384941308276095706829723540,4753999269073694484289868011413,4753999269073784573876213421974,34888131550802225155689387042215831,4575698425240308019120022460312,25962752089563983933305315077920666,84415795448659206311368474191241451420,84326495261242779056292353969000300641636402474760296783706574080990026763346068988068528559726236086391455979421,23773378450699958707557758138436855767389804446,4549891071638355204385110300131858758770988960,380175675588462988768275641928414807704264011692480418,110356576607101797107680383093341082296983585298339,107066489577462889866352630024235140246282740528980237018568612,957920064176400335405481564922562188691585974896367525,10544455389054108863896824961368565069603307131488668096423,41525220100862877964251875972515894473200767380016032960054335772542736296,239227109105764552280160844310669531044815987214734621392018142769024878165262208342267817,203419836084259914044973322444098430557583144357325585736304736432717394380359805303887786,2060145019191591904061881325483,2060145019929749903983484868524,16588256289074267417921800925828218149097963704880177361901137752539807589501872422757215619880877,5278679097571677947133996210094,250569294921735001846295281856107616175,181448059778641439907432735099429427120,14318200083846341834907335207573727594965735345,4415972265571236923769334239126186433024464818,4549891071638355204385111628441567045143861171,5528167997219478641691454925278395539957618426966718463003611947865332864864651513633267900753087817566718333359398950836,93547390251300693115780874041167889479332961851318,25962742186043669632255315518953400,8028758316631221398439829035508165547103721403,9456006026617632002532508992797327201161811902,220665883629064880959728941110247462848,26611719850481367213785215750379457,13731926382360396385415947527508707368446312877937839839170,2535573241235889011043306936260,167499928180405556846685500115184261062,1372162077331204079098363712612887889188808,2901987845635574478656286654553290894022601,38944732321035051327637748905187274,33184409132009621439287648768104397,167497494330895010509609956180260984783,271844407573464186166708255270979114961,329669071140206931710287196826682005458,40323936174083364916466161992636371,82218968219229460580328753888158462485672856655828,25151990502776707549752960349837271,25962742186043669560208717403035608,26936109643867417779956117622101978,19554471407518985271453898510112732,8762912169371864912962428359251934,1747759363501921314341154154637757568358368,271180767438244252285369801768826574818,30181453675467800454776167274780643,388070943804739122054141924,4922355490000410756402681747429,11182440455692914820428643752111965818114781164132641445863,5531107544767589404002469091429691614317320169,66690969631197032296141588486259545276733544048763995127125998,4179560028158991884237173528559,8032388858218151860399957738625009,11419293812695958807772810829384171085278648310,227315350190570389196951915093632980984,36541956938209240966662420811063165305217582471161,37484279964356260222626800415053819,121319088017330268441941222807873188454673724577788,1069699889406013868998261839871]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 811658886585175070722454438547466019857298037300851244722993136099776038732135811372678768612133273917699506264272947799003970549344749372850178290910321727341911385446317070921706188461449647191548312708888809310970299491364595795474458776084446823617630850025162912769842731314807798337453209566408274513254764377246905175070237936595858384604146003825236451892716663145829244453588959286236446849460888568783900457952794255769718749753808880169781188858555971320440201093140115517094535630921645581460830546154553127958744113117935747553274010188192250807402790352166870761069343494990249450158158503821135554520711592558548997426578679108021521130907315142447111238584112930183944812577287741033397646439270691003317749707091736486941881953570007645991128656137483700894190796964049191264578342167171456698810223023104990404252769112722482517987017749330063552391241739109658104178477265930643755564567545677551594337630343295497151739222017544685564404575999103329987465935522518861659262604138440946089186505535025727887888727318263114864282383036279741873908846346153528969654567987849754556912959476183461963565342019591419273946371996262197684607732827876661683683569961672756866353517878628145439587766308140997614864554792328976704128656096086164736412515618360437545998097594074924035501331957932566407627756525910594904091172640522857145402360751515261591224521840320215580235632772562220290151784836619922831278423067898815833986006257216851891620959778585174432339937738770787328977004257094846554839466527380447639515652216610665706916348134619246398802298477701291174013199576100616913769546290632581458482071385856986361819931008848453218227419414040627043475814969874877449336164538100147599217042591880970291118076480263345046967331618427902762055308522660042758438375368315541657794035726802059783522327245164526795447376908672151316332645509397723601006197189632540013021228017936712087935225351627889048545605376987864493417707491741100045731972019532619116573657242619166691278044286775140395835280835569154028258928989858569645284070109304479777662745714382906312059537618675261627158516701682025948972426612593550245927147854407942768591773503229112438201099806187441522466703743350681890031796874982082718574096593322615791155194048386320063800085484240470322128030815399315799128512268552877669242118227073009087164525081635006305289787749013056909325554220190404198234453380286778784846201804046036619979558948606451189564603936404466152855346199645504556045864210723562475343207968064574776406142164278693991974210092807142381473437315415533905351240687053467530233360620214958486426052511494982572533121862611845746507710441345634953673963752550822672347783753997530738292347751177066597492448884537618872920815303370774339882808272954034310736618044160505500016172803057608776234704052016949074017461007200220700656444766080931748348731530763224343467939306818190338859574618272835998410862476718358890756956553701125567967809760746766532594686687063691269873705292072742772921985517407876579886313514834700884598212390387798522560244394569483385098839525215779348088599019066617618583745669192679709655121587075835310256352392041916278674510668352488739002893361137086033288140506320312509956821051209246237021781609614252582962145208878113001591908552582669412093404662099681633351894548242356359406824482956770814266290225005716848222955435018552765491509967790070454907027074089525778179146366357352545794505220341453501646337561380983098535981591412663474532747337893259106027926256306875831019567702657137993343714522381934029759822826833594987699513926443733743439747015751760185164064798818038164103934313782633037059181460101819142091017224683510029634325841520783719007210945916389776255773166072309591097768972066275450668254963330403992937940487489715582863881779704919383310054950193768778275710625627489344571765321709746652324036332835792997471062489453399672782884242368988766066642677697562494559220150547974310169005727124873251241407177436780852563942341225272289305077910736068734047477708524238985732863444344157167401385469476660541643270786705297288045956408797056934)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1486409877147907927196495103754901710280705,111011018525697099353492704323385711296238420806866299242807208140680230301842160662619672441042081795,5457522661982903400644051579966136397229379007909494014493627459642365811532905261700280215856015481558973233967336101893,8385570780066202678492333808629077863970020206624017738728998749965152601050030392780082688317148136076318731,20717166304052408080615233874915344977649709618424568585915203135979326000810811631327085541393279379975173421170640152197564782526699540,1372162074978206872122237439665054342191126,20716240224928106768014379341794092574308201055684519823785322315918997524060549642430451020910807816071023619921851811088703769903470620,138253991962742876746082888319190013982,4753995642296361760984998615071,2262661627033165014754061257219945939569122083633250246580707976765917589601371368595212173119063011765592179681374181373574257940512,414709737232164264875881844027664910116576364561661597472327997481,366248146099931098617510683977112546459957948967330423597606946462518737738996591538950001257947735797888039899188255043205830698,20446451664062114130562110789818412,13045727517036986792203046685924415822942896730077643479085,16588256289073417485443780711209438628715654274844315944719712735445371434446703254054153945716782,26611719828719521742976185782540335,16988753858307313167914693323342837175133334992387417130894585865740259047358543059675450152425521,24015393153007870083274670648596531,4040897443360881755720910542901,110356576607101796621070923332704526101786609883200,14318020388172696730525442357800960131483146309,8825922514883409377528334892784375847281111921524313424978828245629537446569062863334199277194185973929449551,3288099321908715335158465960022,26936109663210968817620531005495383,12947516120026046677077149256520357755266402762425876420696,21905626349338176376777806958401625,1742442458415266419026415990804232861685850,4314078590733205327659131019441986133993034400690284101137523502323814,227087666155993303978777317198565540791966569912658640070567998290319722518657,35339273541604490807566324430217932508003237424806448085807211201796610182,25962742186043669524162322023094408,107065778460608850265677198616495065101089477778196250826479758,5538208120171570175295207516217554161958652009114990433878573385472302524604357530411522646522749519240590139549349419155,27748455833808976500777612638623893,18590744135250727785713585249195378716633044466741309443406711614209527061094289775496401036351639,220665883638958728981813157163832842393,3307908780684068553995091122332,354246563187936337726579457820912326813,2221506862731739638513984881681030481221790,3248480403915251002112605722783,3248459852176353591022632310945,45286449619655412310648681829443694514579819785411685900548864809060244405929833317815485545886444782674523126976749613717668,356905019179506169472387071941473015974,4753999269073784576075235334311,24015403004543045903271312713062568,196734181383506071096749467152341538985,2548196547413561376236384886320862102952106,14987908427791193491983169240438849715256563884,38944454995868555241400827590482094,166630009720717628836506737785974495909369874585777,165125096236772773007839459468350061464365807003054903571023005661147512590936405474121912,25513157709174282682218376104739414928141933905928956340705470,196739780002063761798353350045605304512,24015571418791378817272311907096769,227315350220309965244915521538904234178,371667482932073556631718494633258817616503542072298862949187177214652962822088264535705101561781330195303469657538276641478908103,22068687851214777970012095779477705,30506001937267399984085400833792204,296780182180084012392045985192317270989413401431489601069672341124048684537944172562107090999357779408767695779371213,249905249059174629048569045480667125966,4549891071639085450359005602841166739734108367,555406624712464991541471901739480915220690,3050580465614672569824460445909,27098319412768532356438579984406743,26936753373896624423361109497649369,26936753373896624423361113792878811,58310428936445423040154049608007468084591563497910186502351066922830076126,303081914828468366882441278353660188913,8411430918185212261589456372885063198475678367046387174136686495805115928182014577588767931079038,12163321420428110762377733169304316075284819795064770697600,167499604147192101635728553459038296450,754363214842257228800636795601455496164372888251013513,546342266106686852926139896741452296699574282502429909944908454286,2341300876746955265890076960502016124557712,30506001937267399713873821238073749,3308016377443467717804030368150,27831090332217220800154061156216927446562074467519600195743632154438343071,271180767438244252285243683387074156960,126335401847792376996346157149151641765259560562508365380046525718164997503487757978278339,25151990491888110851714699422800325,159161407354223783053200459685338216780525274521931800092891334364067895344945817813359050,18198780250060007898170634172775072628998937035,22068687848796336359231651895089612,1372138144005989349305321494051167874193871,33103031852386599208161214190033360,30506001937264890686415434141702610,816266687895827538319177707404778850677804369534072676371131701715,27831090332213604821761545161100170971402674006923918482462620495179422171,25963197756447100751516811624716765,14274088619337862504664399796668290998189955553,11240517566067110226920656994447801960406751717,200727544703059504717698561060331887078,167496764154242131515010954620709116391,31072999956344056593418971895779466343007250393390599159056424286414026938381969127016464462611377347370206969035358384265727]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3467934782781989385019000578725379308436475579034193169866280298929537805569575339673458754517966774955577092819163697927711829983749105677534556998807923655560169274209338843390323961503842625364449610743975940462996872920529395366831590071249204021134833934947029958675413379369462543187878776170619053109423989757523339489710106986115004294631926086167736422976538942228159044347288267277712326556000733112540061939391341198718704069110758394527794350918188085058016903484396096190403351805175552417571311361311957601092167888373697241691705659696989551704622757330176731291103293349121166300626526706638812174503414670090735140987127518858623901863896834404600106190236189512596501462136130595869450114368386324674513788280704209228041109544510409030881419917999721156697995386764749118019344519440729074096513603585661607304224902290933744981134060130851383507565224620726105907715015084976272365800290378484601300046303985378799479671742202607909089626083797876780536173966566770104434564946998051696256159126699630606843432062349530857040902334406743300746198097682137062185648584177079597976568273418708892312339372316894138687420519324603214687499589834021228399538130730553229974414767164151810973383993585897905875347259735174341771235946285845667541131553571827381297128477615751835669821566868227104366292014787013284110799428288169930895374779026337137963277387745913473493110221491445596449037571269957020093696974682914618606151306002782686816128160265456704659583885439121955382720509933660534699864891772672339093311543710519291461117375641953211222153262021651013728741850072514200456785720124764211634907560415826101232974238192243010006554943873246774597336493598888461033381167935879338275855813164775192133662510422883562024677646460473026326777983289964350733141882841786857128197699055874815418228329073493845706054902943016054967949370291555265385176558071017765085466370007438173634832589635190074397667063264260661393429177334588803696386282476798283592721520427589581484959346430556489894892588175227832628053029292847794025827425010842849153389746756666404370603391745244630301035098901865708706122450016627172571522590797860648754130247427924012296693031045740306508795970250791367305231403444786438695951008301030108462590829578372345576772254327268145109920135854743689400352844008300214182836639274250552913960066931867392981123193291770476010620771210549652528477428940787676804015675122195836978131905788246976002582814195139438030156930535040658452098740049237380718392399129044698419409328786979172536390589414739961205284408706063797678472104758917369763652361711467981206497962596753663433721856337420048736575451679331655434021623030454281124940133055366494523492777837175568072372442165414671817712555007858099677876253316048176290692048147105376705659087285674748801247184057015459343922314137686192537771869762951423812968296104834855803204031354264674740470361895335224514449458171169056838451607206936266498370033524581812729934900279937319754544783805565778123452784943027785270384750882748846860185060163412414503779038891366746271986607611733552709000010)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [67092091102135046869686759544869552669145451684137300488460829,40242836246230291163457577316522558,549633676342755305694902997243096832628317234070319076734624963135,15300377828438766317087865304837113482226631935938668249788920928361912118416892861006,126335402425914245873784178894597330498998088934462258898127658863668534163418116450786074,1287211000938231860637267240020185697034149502859549476,125340695170572188663797251635159217101785757791639601493303906556921343474395505148140380,175401428183101427229613827673078337083423846734700,271180037271534788895349201488803273655,270789515885706235979711139809803701777397804386464210918962829386798931519029489817230928150202955471386750095914711379769138175]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1007690566533598024989819085854277480058565155425028173352404833963913906318764879988689060119878122365447216669110613861758216318304014928704953609324089120287204572695230208336966030955305888510655819426161007902081482641296594220875883815012867816559607607590585024166959569198368160919977338230767549780632624616298737974165694048627428254846294043091016476607189651423024304209517138063057870398590372621435059996731413060071490605782379708867583638866853380088773141813789205357684460729867320787031632644067753360325578826377960845999259900970044182041755990892815108669247295921387300478663575435700013373498430910454669620928523473977842533611446185205290103341090951252642827201849660520098807780965309003895416815999836530752323682888670303627344812654762106363267696334162357319294365481592137925438922137670222648729413812042970329388420846968543765658110835362599138478270107217487048350075314188932405517216548094925192103227592328007990906265047305901905506394039037229634596448741371618467041193132641847554692965347368817312036586861802096682305909782617921811291548883918778644773695721112366614385858312417777507480714666830477815953421526874145875576752842956820688218911001275070208312584513892043224925844764664155146393318397938938118605908802789092068376781503003735921629674927540105429517354202762985163902784903566969793035082492140869705928570146379677692478879076615526014760093496156809077799614460406684406084831924203245103585438169664385915077847410723698564590259491484494587712832333718152523975492561665309112507716764767937696329649845167982799867493474408271922554534062744788978888205283874617265275808056599816880835533919222845713036823583729726312258218930178330876269182269366270004084836598302960439887654501296445981179525666347800521724419485282191027664188348357843520120403857250175943876697291766273543120143990914182312830687467868022622670902756251303097647706212715530852453378356677139193941877491171247334962744171569111603321170132905758689489010628461691641899791535363536344805987711502769710395363306989339373074047485386930448758272927143847830715298262889680888394734383903085146987350859094645523197588733242504564356951733042865139731318791523025917615613245315167867576604502604837693449933282827920093288796271533423068563889507093522082466554951709915536827811794795944588184233417506020153861436968925019138821095742759688868057852025691255031612080278622756703578136910380996388950247298381220386178625339368645181876216063010347525339074175555134863682605468862434402756425807878800547639824518399898199873324127728494782565866943806067601023468339545438638292939076790096572900281703455311707908438673441499105805682317823948660922873505595714959925295099523343620824455611484829102312055119152)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [8478225339785949216874776223769367323666448308348613081258985323615937009233060490824845516446729,13470597561009150779882696657694156619090336778,116933601937926906882782451130246118097861403417615,24015016766041863045010915011599377,25963197755239946611986586878254101,304676610985058256224459857,568964071289049055106156070147079436062067581033540839981409431902781703333482939846882254547795644095738,3397237984491910000207475342098694748320342874714384634010951397678408,38182532481023097728447535760890995920819199631300112402862368596162015664672995911833349800581966250074404134221,58751062227443056038896207673931339219246248688783221142985777395920543096,94535371519146083955268545075504045629185269198607921033950737617869230518370016018776184070001314764327447055823177191532240441976960425343,564477745477885381031426541201971143788941318742349628023940910494640313970616725138171530336231078600148,6810683830806812273380904413850557895351212119165750223936984723852854162842679248019188676152268346029445855372190572459350478058501067553848656491965778599423]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 35367275409541990470377361926517316044468817456514962047016562861982550103175842936126040395316022717154616915512296211542700811923860633096563057245094900947329459490071046228459541240647545706093434314390087941434188641533963337868668003132251392472302355016981792885982178730411361675613809375128976868772502149920547784067624219432369240906873132205372958461268751910649404462477038786392089901818234941550276950031940833490170947588086522109611990985270874332481122008385148241424583376538079994492628225924006552511450202574522028051468548299069175049754735697185530797658840337293812106271385977760575401065987997163127006079272375724574907144517614770382605734623971217491468024520919720764417232072798456125042520971058706450955525297162166537300860246065562777808588983066394175197988103583716127586825411462493069763359305112294492308706956872420785675236507532570505845200012877172680306485172527926575695451349463661162969222536366054191153306522773610310730031492368297756656973047167205173303820844669548254490076473144753650673697417229797696716536598029857084885428875747548550206222650702568526010854424940979561064905212516042204032614632241281371023666593472895537307459052816630757241924352586712148722140372552165086452204422737957237086048580324803490933116484517567884171948633146824203466479399061506525557173489732970032692014160312392971763746970740741869374769081491904421946444141672267061964055522952966965957437341391684505304789662440325070518049052400736768897877035615998387843069367491184120633857376184481240930614886807445458212850093874720570748027928619144935238694623229731759068183069060443972556254184558963020927980953300683269061556424121727398804778803819979402868249922288198355739905530091482568275256015777047933020799758962288647161731817149490631325349434438784619823161518822239408806036301635991514372866151302250742829416482982520782406320510937818229036946549292887332901109225020609436197929539595075677206809357330884209440370490421871854168815641658076475964719472074482264230804087166219025072486613495989220586541430622828694377916024110385082425504386806426471238394490767007883891213118672967259703066859055720812069535521202148718502826676084756244763436438008181845940688818225241733271201832590865886647832488493033449538225808483242411456444359358864232340972170904835082348690126863181283632226813981272510933320803941411455881618816820819272836506077850869486038566858783072141704986932493032589420485296401488224524083939158711522087444624822435970248586098591530151774793678006244665310999546570760418772464714995113944785549825652227245298423626433421938090832340589859867016011584058359368317782599472146995981252964278697490221315434134008548652317262781763665215908968)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [153389001318353531435787346070054971570689945844303205672124122349278262996740997921380270264197160517,24015403000916268444427422236155462,33103021987555305858152680600641095,20446778557613036977077650498133577,8478225339785949216874776223769367326478687974496293004766744271321750935230687515701696532684362,17971703118293585970976053905829318783953987921297938667689982472778317325338056695449,6092249123324482298945893817724035239802446775299011817295014385284709102505780279821744816070010856418680502,3557522012607033113930965089902180057000664180104255902503643755133376290241290068,124685841589220755478952050135785172325481988750226092081066342195722270560223772629991724528793919354,8478225339785949216874777549147308722887343606792496283219135025039580459741705520178799526911947,22068856289640299525054743957774284,69453621983526495984638166825118657115475544541991838361673607771061755979637232426316878807360970708,38483182629838483495600679728323261318646818030146219029058744755176504822230734563607990415089971251611900682232,2562386379444561666475344735090566754403602504932136519973910367282392444651771931217223396772878190403222868303617826813,12162770674362257799997488557859549497480797943615134638079]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 283450383334265505444417206289433880439506005853209220170722328389832520546605487161637230995179102663712948184818391239550611917526867526032904079844091560540050584786537741140913576696458424994674797532494414335775324858399261682124856369587454455892627952126868846860828173291107117385222230952976324476138018919565858999517957088208663133667030017228243053828512183855285324862014394349754751389825186078021750014000613845306792877367166763134910685292394467358195478473226909726517021881473205366397869417564847888511440776522449863451611919164964860243672564857969572553840856391319960142594220586018836794844712182518565668754641654438188162273687303412009923148786498444060573094072051011372654912180927090812481917775066836177220714603558273039372341800603880885459667652208514711788098069679518862229926741354612806599737745843014104639319763846694947547210497604837048173922480118632184095861993403615557139942833340682559082375129435417628725724572340325721561157546441930884947671614786205068075412641346925664689237672637681482394462106590940064266551207621227810040909623328946972180575082412737553724937501729216462171111481949570433217237471479296342854477709553457095544127368066146578497762853757693936821140410072576373393238299045891038722140153066553124062487925982242345682244790237522554380251581788371263245440911879317662994154467612693082105180633384729343634685612364963317891266726227255706114281602060462827777774281198859905725838520238083647915405258792272462243802868434420081202281770576917538547090076449490017630419053965084313528064626944722683596027952387793133838282080046562345730517865676219963099081315057641918700198391133894306519595117511176505559102094398228081685525352936292897980279102431285546236892071568250447468121601339929597567551740476940670537417385010485200163773633254076367557276162035600004626324532262672802439857485080598794313893794011525587961247042980195444849099466717451604848926669452762039463322527892503028031201999341641896798741350438268390842954968009544316231095059090559804640729469899508212905135056154159495415177960661939537750777315258456722139676462478801126218617464995724470112245703028886958064326341314767655361742720067691518149792389739115890569564912331838477697032166392792758665801757485743438811556869776500107731438515647132572157537973394726918052362898479185752387151470789762221731554679128516860347154599520661833386925721208259549480282973133843618291413538445803236776976275383545754230968416703572676259138535981865600806109668497037226987670749817349542997011232225453035596534780422188493612778053879244887838262788400948998481945764815556227060956108183244347417859780195640607391910934188419222660458975132448590043918874797633814878217652327067429498050471675472155866832844)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1034939616673089504013034207003096597127251990765211557770872231886711060697395079444512743834,303082807254484881892923334490434150811,271180767418438420582623332003373392284,180786690857339584946068480707029901725,2700651024622568861949056900735418999677342,33207904660844987031968,1633822721580905438476126380370688836932163852515622082816553853376102009827266254894230774178,200727544703063131495139386151300014500,26611551472499923282298785941791142,5659434548798245979468905643859391775874410179085745777523384917963855499141052723759216260416457470758951426456392147367,592297633689114649912927876953730464742549572630449785153422296217899046944893017795742639113795643130026916009058729,83125068982083104245536411995429638222256677061041492990418898205568565705931400028582541920077307068634934387120,180786690887019920381739585985157636530,877158584423468342096732004425427544475277394082983953800508842419,3268310416200443119517873316277,180786690857339584503274565343962735030,197402040834368852134777561208724890043,676026896984926920496811224991986947905004372468320356327341389261185091485480461559013720927692448460406667180351933,2177973983284185192088931761632634967269822,12132972043740226352335666283631421527484015041,1617102234340368855650580028787683085099458,2177973983284185192088931905767614252425667,30506001937267399659755852475965892,3557401683475375849966136619234757005730490413920552348026693997196084619956855257,160783378864865326135390831065018459898945068507613,111087096296623430210402487617475734536012823326532767896936927,6810377096099532866867398308544088636542460177577315651965673859958288598820929639779082301986077982604249547765158396632707950988214190488109262190297254830591]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 876943990241332500381693940134816562610506599564956691571319258191210039131458126027696318052314795788780556179747357864497849138613705984446870906645279019918881070466510721698678237391179826584698404892499990774386576231592236269292238667911229238630204184041550747217926395640466842871665192363342942716181968489647518734559920914282627305027252817234183619497041401507812197191449122458933812077468855602194587267807094727690811683676422464244269671573962073983987668864816856055867939845243020636841676107445673827452978489492243099410833831464736900935854614136496068753315443631187959805235001245074323110817156780230884609845056311702544235574897446994488158182247684856855511389073264978133190917621067965724875262182498993726417922027329188624127622426909973995957770032002297758998045850997476479577108548014544927368982516613659303672855329076744844916314668772251331919624845905668028926331100687089411911956900414063430704043937377270591854606828258969913729776010041785247331213926163063537640402842442997536264989273652614157547085109430207655645080215775606109145065333726583798069393574008869635273542867805342522334210548335429476928437810074568260788751089239961520208714266841879536895682391667010640445541454683674901809629391215893589440760366421332815288217779539181507559922080127942223722581021113672066727171522727631344145476712065431944034986374723367146867004036707263423226825259705589645910096305219035116171924566270330035581840203121097181953282253556561346048324020527833231646485302368071265337356274971990697753469625340365860201483974749940077302210195131494519129745162249495175675585259734982486853176446982056908977497430392377067927286128183230506163347020652574550101446755826907248977774963619466983186430921208538341071019139591878449576031154268433064632614105774386007719675476666472027702408036252846567382172127600299808821549855932861666097798551759013675603580824943839905934767145569293158445513515850573402578873191812097590429797178400247451152125316592681409673175487929172292513753882521602252382303363702238412017023577166268843183555732169999653868345060668706801700366942253194761667972101911093343409683041335772738612307751916105982114254497118087974924045226739442284536772225857276996461571339713190661360225181306691024469563324790710720871459617097579718522463885560112176160812773598284222641362437004868165177221754384880755029707249655843678206907779236663885018972918468917898101178283452922083801558903691981694386515271663191227962185843451740293242826154702758718309868050927698599267534413467986414906580890771833918545285508685173495749372972896558808655099506309474420771379187993376433467817340263509729374361902469144057660055097476983099418313427175632705802345881029376209580981486763361968750203819226407286701424957977842568229)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [204715715834702797636837746147764380384,13247426716993504584752901622648199924745872103,1110994602281569718494097951603088666138088919039953728489247455263666333603233762216972031543092764058381,3248500954916242623680628400929,1110994602281569718494401508485928882664496827824131769536867965301327200300501565038691836783100516475730,168166895938199379711508146237491520388,74557585669247951944938704236810259275802414487759265331477832937635557391481028448114575179707560535471486509979,359057019281897600602710943,5449921675389958815032174393971286784464016363463744554964727855589488009209056883380519932302712070335472576,488765678850024228455035170516371044278474437759480259500871820235,82523842080893550319412438413316050199081465621118696909536080458934709369766039286664843290244851542665772245968,1436823097477549320012627594263930459104134672036439004,270012580271530385986916114260071232927108726511704447838316453516848569024258089469099277070161924947866415559762412319032690902590277497553442431250820720607412847262288299795455]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 14778485418383203231337752229443303553763603847721531228947230058150771017369546921946179431440618386571860289870402490868342934770093757722164981553084743436084182457803147457101010184978286471504124422416992920201938176982323085844961626011583893249102438520527595497110900220875062430858644199796378177597678440271622984504627746687056781130202515380113627586522736564738445224009990490704657140353291366415276300549862326108351368473154661268916690908486945165458281239057871992091219704881943474150226131716237723495901150536916299408950240626262065986756880715043618437306717664104556129110704120859385253725710094744997957598261722086108797408340965880969283737613451299249778717048319177041650936111462956880607010727028725621130757928019687209971242990586892503305034746682852655550457730035643955706605300830118744962062981644085671167246503252110202066816197080207609479614632835595621312828882431636218642886040628589168678281370925321924926059706268534720465083757313456809331540815795191086922832829768356314192641719498901237714568893683060909708309202623813689231423535000525316320304927974144840309726943310952405728725964890558790446161186962509249418669186010133364013284488849863106738087883537451866360690431403408042569960343545083668041594327657006633248280729406434952711522157152422908558407176648953477837912276811250419807214552773803596008082150544416290724260151980470750144966958387031375630055702291459763559296502128755918358374864336056314882278109296262852237099283025465479718271838459623225388314353540703871970132674979521053591534350408678764407451329518999261523407146844529013985338808772480153343470374034450534170557737694609812907748973363305472384907484113135414837994672476175797400966046607404363275632285193648030658837790108394356838082226562017948439985864282399251725238473417901376679758628115769485950219618572469950307946496443233781905268049067894298225737716168775684004445589336864866490971989869656313652898138221492669025658485406638676609589941697095417454121417974127566598754630228452287939855420028425665018884236854770797686465593125116877616956503119745720250317528053788029724065838543655943108290111519790411257954474477322997982944591652627466171551191750462595529705979237105108659169709769543223469891837434688154874491964797986583737304918295589115154951998027354072239298124738379338613819100145312746718048610640119304616279389209362740639489925260404337835394904602633750840589549015478454764073047840192438960478571960267144941819173778327096317084455687588119570347613115480611361247605660173331288845170922206617279922695205190997932298290694625190608198246243936507663063589542840226897871453068601626146272658559653108873131024353299167017085172327980886427993659428999610036526768609485274477859468499268)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1377623211525729327059155471279942472180762,135619458286324428527111566357798909440684682499994351622222589753865519238666324367271533124308280505,81210161378830057606580441140304189752752411567559178852861185625565497794700307773162691619717227775,36997502145960387247928571922228480,204715715884220399208252957143729349999,81210161378830057606580447474671799862506102119169868141447331461269208939682595062336435157519672696,1617171363364472302282781152602195818030467,197400174902200499310506621271359464840,365738052524396893083595367399662846620323081601216485402549396492906023539780243885046282210707865388193178307372450,365738052561115272214780742702882109685273651616024155475439146336125821208282668066006679771573600681718120452302305,13912136606666036737166289896971052041200180735693614021490706968838031409054954741997932354862922346835566663604442173676881633380337247306156975615]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 68854775800020422901250077245664970478669595979178417913462383356300143404899049115312295029495524823376029337137847987651721644814105930971423368469218309181737783199495549720745438842895284646023844840137203711302119971850423515158621470503842198646656485217439908384825805606328153088236246798904378236831490001930694300295589046304626219674903207642196975352191497764060209696810062921493721444837590527850192889991027686673708748513366966547716216805698644347627852206294964665648312360841281134857651694248189885525320418323892273876575189443481967018559838186339327280360567118924190375726694266362390963957030880791694867118047573703869014091911393912460858726993930281649465826271004971795169837698453764858498052299158351295388289368674716121070105624678515900455138474616317743295281511399976050734052985007101877411395837264727735012884157831388769030177079435734431586277360010294955773386098148775554526817840091101007399590768827864960960701132941707220264922110594147541847594383045988944930697734893464573130758704281494754561753612582783064751551260697349073064881771450556892165177423024371473318241867020375805876991694673718413700797329064787536785256946335991003608420401635934129186979619351764566317662712355542776819097982824849909426762252519447138571709556188715991739198062320444414257447907379221122689490961274265728842631201579383630252683551909333045597683960313709442128437869860894118499219154347496551601711420256846650794273175842772213799663999849960937577199921724346863276222046172763019831443940365217669892676312860973158386542681049069580749852362053504356939536631747986800925618542995766776184170295618047368898908799963900708406160709481062056070668502405613022997492078753587854429949013674050543529187658487197805909902557492802626255471411779267620232159532071910955154793515446277959201010130479132362500710207754850493535537308424395473467519354081593018432517762470812295950175129272875530320021525459831866944077341727992706783679278096038018915933349499960890090184087944332448356542380943594044939896847514382912486561106127774824282919092398165669114123580460300932619645735428603825930406907837500909940513737741675974388650537913394975388414697583707378496378805212094805817126280623685934955505348261010353954925263887752931960000935761563419592890543977741203034896433368848498597833394946259658914797420955286578018389761312098299040179836693305030319768811747978235839636805931588126015890335161261753892653572606489469943321022992798917937784111374478047303627996686801261135073468936999286458673624608036346505388487002848532358722761137302628171672198270288240329799900069840479850320727408990312265222881037644738970196611178288087895704469657301730500804532039291777006997292)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3308045391662868248526655530535,611998636787311889519067397003802271645089442265682508487396442920021907830641623101449772241238100950430230004213290,30506001937269170583286100799530539,568963797548903444861882306920217415016799295519795587826234641544730446822562862208283031922753597974062,46360584873630875792807640331276999172657796099216529655301504381356697046463028538408799685782033347060532146116386541905458,3288098111949878052395382515253,4660951429520617020308539858290421063817619828898165455487487998738111549801058928611924765609277708314977850,4660951429520617020308539858290421063817619828898165455472514183177570893209876093450118777193033708247033403,4660951429520617020308539858290421063817619828898165455487487998738111549801058928611925060919332268146796092,568963797548903444861882306920217415016799295519795587828062499845960882544044860849483835772149996561981,4660951429520617020308539858290421063817619828898165455472514183177570897862336377591861580310762681534621246,69453588567981377546616492543971852419042882753881297342069658386372842753858824766412057214841890367,568963797548903444861882306920217415016799295519795587828062499845960882300685661002752640127666288174656,4660951429520617020308539858290421063817619828898165455472514183534431822364358090526044637060260519229892161,5871925420732131973168563374280262785854236656476367635961901953978263663596909976309869642111375878811395650,5871925420732131973168563374280262785854236656476367635961901954201390897633828369634197678507289596842321475,69453588567981377546616492543971852419042882753881297342292785625727646765216790234868202521327937093,4660951429520617020308539858290421063817619828898165455472514183177570897862174078694905152389424067914081862,69453588567981377546616492543971852419042882753881297342069658391690728371892462198472288805712930375,4660951429520617020308539858290421063817619828898165455487487998738111547807216934934551251401487693094430280,656327848222806177274153129226536182570214201165328429834425115516153465910966878902079912077288740454246996756244041,568963797548903444861882306920217415016799295519795587828062499845960882544044860849483997921530475554378,568963797548903444861882306920217415016799295519795587826234641501166328001910387023695527128039275210316,4660951429520617020308539858290421063817619828898165455472514183177565448027391360539826246906579907359385165,4660951429520617020308539858290421063817619828898165455472514183177554559656263888403871207010274879266203215,568963797548903444861882306920217415016799295519795587826234641501167657716684002427208521109833586419280,4660951429520617020308539858290421063817619828898165455472514183177565448692005358432284183358483437231122001,4660951429520617020308539858290421063817619828898165455487487998738155111926199826874686654227632239717492306,568963797548903444861882306920217415016799295519795587828062499845966200186194746244140438372708658554451,4660951429520617020308539858290421063817619828898165455472514183177570892545262095555241660900298815382333013,69453588567981377546616492543971852419042882753881297342069658391690728292659463243059745140519315030,568963797548903444861882306920217415016799295519795587828062499845966200186273979243095850916373852169815,69453588567981377546616492543971852419042882753881297342069658391690728292659463243059729747088090712,3046560694211244281532529152709823389032348139443309393113369255409880781292323790598426391890434351302036188636519704153,31072858658280448380781762188476282025369071906034223736999787103900633830531881694754637538580308079134438776709191080978010,4660951429520617020308539858290421063817619828898165455487487998738111549801058928611923437407675603402991195,5871925420732131973168563374280262785854236656476367635961901954201390897633828270591738324139783048059266652,716787771085465328755928146274446140851345601997841732465338805094039126424337486311832051888275289384541,4660951429520617020308539858290421063817619828898165455484494843384857860624577782074521817985022358466963040,568963797548903444861882306920217415016799295519795587827697124436628156814513751518079331417920127477345,568963797548903444861882306920217415016799295519795587826966373617962705355421812622035472950291354199651,568963797548903444861882306920217415016799295519795587826234641501167657229906171940896758640192520300132,4660951429520617020308539858290421063817619828898165455487487998738111549800977798973510158927581919309833829,5871925420732131973168563374280262785854223171566319472356055491330368523668172687872573093440832485715977830,69453588567981377546616492543971852419042882753881297342069658391690728371892462198670466980794967658,45397291991282169245668190013018598989134254149247845904728312123757022769756384388791475736325945406457422915179,1227449572302004688763024986246765644961967165581279351990840330448849964395521755152826494681191045768893,8478221260739914251339387001050806374927081909706543988149501241187520381774623163053000508942014,2429075287860746132991294650373794800602727175134132893406088025676921223626068673325296429117586572799100362957011742001234555545286,1034939118742739422631006964012488170251900007878898186103286787047148688352984452023321732934,8478221260739914251295958562496585408359233409255041775043979644669876213301345665362982911190869,36997502145960387247928572459099990,24989444016599512308080211212937047,568963797548903444861882306920217415016799295519795587827697124436628156814513751518079493567300606469978,171958756320715009739186684348560227893404825189693478030911043205638339414924309875492901181036419321431381690625183666235615069,96427464760771940617442738043359719856657160984399343071668063,21696115886713367581569410883856090192613504910596813965338468,980516218044207988565208049509,1137859782614904749519232413889153511822745785545970077422227642906074191936617807822418899671950400005990,1137859782614892520340727591478916969556563938963195747279827206154181367159131137674667102812575954478951,4991221952191944512710008150484261402023959380688185678192789059529937102734772832896597377555998172281677672,69453588567981377546616492543971852419042882753881297342069712839528540869566008709067164709128611703,506643178420609789378596670627011254870746479997748722627869940781504414623608,568963797548903444861882306920217415016799295519795587828062499845960882544044860847860360153081854404474,1075146929833914002445119207641093043779891682671727479015657043607672630181553733808611320061235868837758,30506001937267399695828636403509119,26611551472500956390102677898504066,539840006167484065328710564226667203680630331127443545233257725423117103456742953376447414903410322941827,199441250192981620907730264458923863836779495150946803996781024617572118404259538299627396,1069691426925276478632840243078,60127351070439651250991029225071395812860605331446284165777533655900174893926066940325764746123616981598989297543,609280023460930726649170916807160815676752854087913290795018195743400525236178324328198012156726013437832,4991221952191944512710008150484261402023959380688185678192789059529953438946841029512676103376670347971635081,4991221952191944512710008150484261402023959380688185678192789059529947994428970314309138349393067662658086794,4991221952191944512710008150484261402023959380688185678192789059529947994428970314309138349483159449099151243,40242806535669791468534312994350988,203386568948766180408340216904882956173,4991221952191944512710008150484261402023959380688185678192789059529947994428970314309138349393083058505230222,1747805223165612392653747998189517231204239,67798660243220823129543466655934424976,609280023460930726649170916807160815676752854087913290795018195743400525236178324328197922080335419516817,5159836853800137316764074813330,334955235183463706199002208409739832568875214820127679084587646776683549260615859873352768266315933282587421419087763,492563259969041623048118511413277633454476184526205968419785730842458235694588526378281536724926060710061126700869524,492563259969041623048118511413277633417420905504163095783550295754520312672225444310370976496498483594174538184763285,492563259969041623048118511413277633454476184526232934948471110767077071329552276238357193800292063816861683705554838,334955235183463706199002208409739832568875214820127679084587646776683549260615859873352768260269975946883374419912599,334955235183463706199002208409739832568875214820127679084587646776682452599077418133460063475011097667962976195422104,334955235183463706199002208409739832568875214820127679084587646776683549260615859873352768266315933282591820539340697,492563259969041623048118381041482389091844557694737829807507878885685926122134995513380317336624363819721877704779674,60127351070439651250991028727869672552379666180066562650295649100206555688587155949382295266416921792768924297115,40888090232356409448120386768767069405380275246597617075755327975669333970362124895950099773572723902812122097564,334955235183463706199002208409739832568875214820127679084587646776683183885206527147623217345107754211832507435952029,60127351070439651250991028727869672552379666180066562650295649100206555688587155949382295266416921792768924297118,33184131783868959159153752777828256,3723877189607818858133502338977,609280023460930726649170916812588790836976300411400018293380822772542420262255344726784735692757254907810,334955235183463706199002208409739832568875214820127679084587646776683549260615859873352768266315933282587421150652323,40888090232356409448120386768767069405380275246597617075755327975669244745603259290517471968305626532400261605284,289791419692917496797961727574533384101,69453588567981377546616492543971852419042882753881297342069658391690728312471340312774035608139048870,5659071313056983831223479762338423850433010874745848779881590804543832824727745108845071723006075722026003057191101245351,48102813046637625124196871162103912741717906689854403673799900808817794233416322085153173919278387956900392183720,35537188440980157873470171854350249,656327848222806177274153129226536182666556838244861478470040914855061620842545590713224017643898117945463130724345770,4460688102808745235149595802857950492928092075,36228049582529786668950925926796541868824878104429881737847171857005079453415161947064530811284611626866858633132,14274121330313343125339654678985121838117857197,5659071313056983831223479762338423850433010874745848779884881813658475236812055047210186424016041193757270216917798463406,226114196687089679900046510788276088844650903466135940227736765601456997595897018881922753174432655038601187976860691128689731503,291109219538546922149200656245973646855319606579979582825295074596037074758295409236471349686786735272170054135445310325034952624,1676260544721728074391595157166590254883226663133915057,371662855671451455422883415658996836297972468728189677994836534985850910385814544212735809165665090348289023294863825491248392114,5376637732641228204229862434623784407615194735946370497203609541432580175414262923211350534333440774818363415052842805171,1484780446829603364548063131017383164029153170867791796,656327848222806177274153129226536182666556838244861478470040914855062352083986107013441824575505017135143434007455669,1592405421648405368327849680818911809573156627112077238,2332246036804215900374415359562191453559487294068923375087175944218551,69453588567981377546883319132565580986924031528049491473198041575523892610512530828063602147242125241,253152159725238578260511547258780514567628759437060357480351134122033344081613142857197498,1023629245613550125186208379979842356135995637278588018402949260880788650890618880764066296263698328692667,13069553034742291292196923496931323401928383117491194406844,357441889324419372432321139092203834936844803946232632870155893424549418194261836941865967785138473895181553057227205128344414141,492563259969041623048118511424716067891901277295725838588323751563973350977784302060714428921887782362807323769022398,4660951429520617020308539858290421063817619828898165455487487998738155111926199925914725943058370514691139519,4660951429520617020308539858290421063817619828898165455472514183177527335072743671382783106470830735439800256,343611360027686931152521571837562431426,26043505326505768456881824881747917,40888090232356409448120386768767069405380275246597617075755327975669333970362124895950099772834691988285043091408,719027515827643132966485588560442560464915537413110084915589068127652503474576713646680472317196213790680,2743953286622934681182226091292588708404225759806485947060942002394582651691642209349305407944288296836812124534167676889,8826101698290706205697099366872066624504137007323720983652387293395498429742409909084151507377617602477139934,82522814573355336974683954072199109980236060901882248331092160490173253568385099693520534212708925554420613228512,217312897518616310053765857970458534498645211463828823340541644478164089347463545041276560300005519148235740972279421876022912995,5013591341936870790268310653162110459664378707893362906077889675566605389578845627297971944471803787830681729112387725303,11630828274861489556238348372332993166038560313611127164145870701038774047687998608026023483123955726912961759512531116946941729080190975]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 29400076695280353816273882914910286604620552164726215794730028439691540894426100201995740222795593094195037695792353941043556514767757759273429966825595869614272611990721797838919869222368940593291255079642876549492180736826331123101224284734965194499795707116248677384938270891236613152583929006059075126235970276887395092417376479475122874463121080197020736710920446861070471179991335259658299017157390037053744754658976371611145259255227656413722434838798742970609853429142254647892235963127949739776132601866318939652919494511496180705251982995689982352839615833139725137476843863933250890878780558371994371884149401910202420750539519190481537462481610261406614185948060292671637038535349469631254660635690818897372110228575883402809217948443835058989663161894750703121977506369966304210432885932242730556212058577193739979067291916445057467657805494155716827029515162634756239471276932532822698419613545564156364694835783299561456763777347766141038325598891911784629879853276601335259191933489242127212089639541225996303550451110028243606911038142903203698744307112098944319832861210464217601238441209703686885945168383094235685975782312142219368286280163887396012906468187458949391623362168062495912486249680166498305336867229349031757481264752560905371044866399754553057102316225689544893246938400595433324876863251844795419525830838061981794231283460783535174180603577671661638892528221234333403503181293366520060927408681327296273577748246786736939989528463873995134862246704602508827317822142257368634933905299324045994295912583945986219980921852900536941877976382346051596632889869442374955110403113539410492527797572298869053616423127004059075608100499271341867221436167951523315670779982630402701288177137097594376362964445921046324265967713432175493711575557978221886989795450609157137341226612939676018938064918744738461263017713455898708098740385102616377902993147504224559262045823178037201177360123873356841353780621280420110452363705570037411244861743607043342058601988840821247934840825674975354784677247669902371001838942230839445655358396811213820767422746103953291032280826364394298380492650093861045018784837111314663262426932408798021215047789871023190515726748912056843122585631326659942982403797011189654297229591982725546012700010165943376868031916996617501868084841825162705361471718444867485079469800537102850449016901888326959520930353883377893500279373058751058356157405217351010195983204973538383416327652146652816108863732591503641385513852572741394548066222242988821801209241173872628626226466258189548511179367724539991835470372171355014045256281552970623357225868278787366534269671791915721350448219061705557480838127491334831890402815690320950748584333038651794260589565162635412528007486826285401094140206251377607665577187449097122393032287477080011864743019522394817726235899619845428865875185423147820464203345882267293755492473959888963114295475155807288201771482556444419021804761688851104844930203374209595619416039342520115532075805775075460262429451434042058110196498562859106331983195358636220572986758090242498531597854677970789734203217290701600940817892214649759355503112938172175113090552876507497982278619667698658414119656763332435814271998011239567877647028798292263138807041075680877591734941386307970395295308275654939179698958908346022434228984666820186612744476633845596475239274266540078538251845523047519520816278556642028)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1077385854023256844060203606306004269716093556383170010468757604650486646211141472485440344812340925016079,14583621685022924784447496690936038762502640744812263512911652653196693403983116768448736747642327031662855380133723479454094463795832918,719027515827643132966485885024378023610981157078022712418474109888068788945426570099231244968094314113153,502436307343419143447191683112018745691388926330395139548872500161493389080321653771982975824632267154032021133699203,719027515827643132966485796070721982101536129773275000328884432548707755163270308113277656755124968728814,918543898965446748368859431140573327903190875463360436113421483090326522312533307633187134171513631010083431790525334934522780480328384140896624015908645338,5890273409660052545261451641411359000725422265088136418939755795542632370824841634890827733793766650369124857,13312599280352960170286591552158058015222214336286023760839689221130418612428304749944543228586641969094946169107220103802691753411959819014414379519]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 74240531847886444806294977589455561139279697344573069801479601334595004788518597591398957722312691570981192579392221334274990555039412683096441535053264224188515335493631226256261266460843161996443746831550092234954160714014589034035873626538596555872156191171722812008073938650240013966852422144307267329800321999960490862873034348930636389758415992859097004328545829415354999189868234425298236629158253163891075214681758962263768883001809834107600847303153327160897436409958401980004045735599228654817909557333150416249131153227226034967456226183502434444949375732221178154657914972390836200582345507210569821471028074527635739164860200529476144002519459782372886681658219678693283719181703920080941171077354700522292132588551220173642832190372204976564874208853931517095092305328362212838866361887830652966636563725761379527170478112075401757660491492689527017051591301365660263286812978787958772299543161537071199543207292956089597132382326536250507339253994183857098840490809863795842640398113031519951216034770715324672144790422495047896668255800279626465535554515846483872409207953256450998931407921055051916821616851588952264801346113159473367012560227870915616699540696233175695273697933507231817404836204969383826785217990236707164626420561995278208578950781556863782321452996872546972466276852640724255145639869277194232556348451060366543679074390802927359572517672116276658108989116316127316157505354100362971415972836523103145817102156669707126797188248014805793019636589757960636034765090520313539470651843890891088478240010289852744308002692448608148679686465639400037830420255611929958238318520971557540373738517802557684413806034380265363657716145776173606425025746549231951108180271823409881686638142187033512747943250239979978421908052266410331788642702742641873613110075622988876541077006588321252569331853259080178499030320072057989602956232285772565664155145007098568648546091532917705767875976875879918891954912847919187732883514118696837399200267326736493840186523468053526948429724396120070646040432232010061025040667325168108573980232317762033920640220368118886720943323919342725099975448182565307910211514224049067347479453714653127693729186156808730122548734170953489122216087651160091220153929475872709534625888618357557105156216113058641209121208432901754903496380439614530253497920392255031317689874098746915239134357734352149277763992542530459502147823028239803377164047368521404689166043834868930523044005875427168280119444682401310921066252061922273302372800389110426490569642586967719898284445989871593329714926755376907823082495141867662271050290542811757694810353391146466927488297921807393899171871899240758980982768478561218553934249828653205350924124615583516111546052366582993788247142739237562097012)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [7504889713348238875853355107164784899615416983421610612984914778414494955320141418465397947286865096946592554,5659055302083386159792648395697523877507872880080656815373769599940327685229441449966354094960333806249888840872026549038,24989711411647998040291584386444080,568963797548903444864310983952744448953426047579601585326859664573147852603899783336474653059578872310577,1377623212093755644252754270853579935329139,11285489353472046237727025467569829245357665140,568963797548903444861882306920217415016799295519795587828062499845960882544044860847860486264865731750773,1047162827177569240103929191898049159735241002039508769970123955510791134814969124748364196726,1307903432148383459146290240014449564349828956428748610051549933028151941184676223139839060860,69453588567981377546616492543971852419042882753881297342069658391690728292659461914732004859961256832,135618023157807479528903316880071547623824097578735033509385774879827481810746603493809889711875009409,371894615992583530460513812586648362918987809990638353651534332935776462560098114981120297753955309937282132406807428,568963797548903444861882306920217415016799295519795587828062499845966200186293786283724417000769553804165,397742645635668722782940041,38944762031595994338911525255293834,612011864311326070618772302784253139275963460333758987892442091407639453222195592637412655155706309735551705026767757,9119687439095139088768229700378732416346740357764104276793826497371744090094255269610632539283062013489687440,397742645509565734193310612,26692542433822621910448136922901398,46362128550656291031589104774405851126952575948092123209986145029064173343553400803628276501673808911395402267015390378961816,2756256404224104916447519913838817491693123017279784655680853473098555537079701918868504514211911267737349719042889655213248894577580,4660951429520617020308539858290421063817619828898165455487487998738111549800977798973508830599857035135789997,397747368290381968579865521,1113243095592668349774396224087591114020730677570910874734475206282163019124609451094634689870434419190706,6037057321083417122004542478742013045591575850786435713265160059907925740311957976521261249308037111450020788,10981343295649671057625787359469564845479136876358890209785677252344398167907447778806219539590077,5578468353269894424497582121810185575953786411405220744702006059316794129111924846407457106476355475045367857256765434825,49455573574315353063461225912483757054033686361967557871946699512176163489536243552374178759802258919295241268217,679756758813599468169047379838405535476287455975414862129101803722053712854431106416396824259563082123111343163812863]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 13483718932046630105521229064296656447502602560893539518105242516350058050555536731360629314529409709155404881714128940510807426728845560765616153281018665000065882640325976404635377773466659246561909060729989100954900339634830851070721512908653811252802678422834964739197799202242355307081103286302993162443578652827369133271855884247340790346669665738743850737411192567695352376546334450769831951254635567768186270101653288274112213755257467602395072089562580982115630358033079163044657880351114009339359549929058908733266493142100160567245729199512282714402061827154101536447212185548495956037677422045842451389832887594073050182461524736144311344156600866230816174783916605220410203292438160500752019904092303488719846422190175287068434867116372226246140297193570642367980837286062381454572925212187428318280447300747324302446771003811139919515381569957348666814785487581835860753694237753435192374847345808252119330869417328452056707536097369109894775829070849945975572261132842036411399339864101903425929167437004884825146100801337580197634093550440965505503353438542375007149544195718348426871310527144085874824950354921488411851606653605511844026346922385390313703353499256779888868032729027970902354084789310512648082453952955695607881458736920869113976780912708457924627324950351420538134634806359228598223409124403679439689655709549566833523480669458287368337420615755241377995310683040920390951415089545817725520706036035385337864942743026812853472861273509125783865589507557838735354189137011135552643215862161659003639855143405595220797147638474958166543819932231758999663148722754989838894383397071877431211579577132293827640666691783507645584947279134730029515255511305478055775703354270694606093522908242044389611605480601883101494101382485512515515916245311559918896049962775521916312092216680722709533079703574443934905192957439961150346394071062929477014028343460123730900325636238999314375716546648020115699617776821139915949768936021661348203711131578565311911842317805559867673160990599517753505268387459890861461338236183508522268111761396021202975180641761532189494750312869754105401272771142077544116533890865038140765325849208110166089603636298969030027154092682887802005163035365983565640396748833302154593704071649869359970737284469156424858370891118363447341659354238513816133992258320351550191939373595892052750417756893285760013034354295100436568097672173431490629374155297603267207425813656664851956451100550866575185828520625453353751272276675871613608454230195510383332092736576894268506455404467553813068951317394792283634396893335793777502039662639169234858491716462766564988880180522815102885032039231670727639338610858686632583149046698848875042596855447583925500080703175316966613150590239118275295744082770180750216796764553348256958374220460175620579147471386514983587361203103411265935503176065513823517)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1340496007769735236526585371028999614926652450727403590061728180217822041980889610438773419465,568963797548903444861882306920217415016799295519795587826234641501170981030092095359423240859793368395211,27098388713229707026021020586585549,4660951429520617020308539858290421063928088212012721714581710010295054279238999997030227912615063094764350928,4660951429520617020308539858290421063817619828898165455487487999095005154704532318884952027218869423525965267,402582038136814802204470742,59181208705353994874327,2384766726459776386244598365254684898206799239526581094243609714279024070359555481556162083683396273106881837846975605763211649986008,8478221260739914251310435445047347769302529996859370525349152090053316489526842523838619641294297,8807603649199423508030417095430777366155711224544040715965351157731982459863031264878804311394495702837079514,69453588584284628004404332555582432735851163946023937163936462118519133789873248238481560673286467035,27748455837436639403337035805306333,568963797548903444861882306920217415016799295519795587826235132182908204027188378489383258791212562361826,14036408005470609760543359786659302,14036407990963499925132623170612712,1047162827177569240103929191898049159735241002039508769970123955510791134814969124748364197353,568963797548903444864007234419911138077628307956281635448930042671813090075551899725324914216676848938490,6686616423403431377458207685421214023198601139626007235443140027592191]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 502799930175393858213119000266145900741255754220738119468148863802760967245047186080943547277748737836543337912637740199595815878209646420500965827078637152746883629253947825121281878121615861915351323577226435586486510210486000281992539313217107986545806902590215760130170617152607950492317478418576765171188325923909045602593434091393761735483240682717113377396427557782962856565547391521832762089399972350089441910030963105973024100296642700472610602229053078251997335358543422270761676443008433487806792577422549989515523254163677352340387160804393853055508924353042105218030683954149713151562452826646600867359023959084794303655324799385926078982002604185386000000373853740023941457380266130810652721345592192315625225541813187333112942956057124841442184159285451964197535813485754074635144139437076457834374935528078615034515641611114471466943800764959404764440964291214840520247258779348673629116603009213714504791677955968608543784299595952334010545007655014565759399946023337379713773379360263228157946133751515544164659227459205904677639491049240636949549197692181852024093784828365124858285875571459337804360584430378958733407507230160937742581090341189467989346993971654917960114913653157622703812899654921894709303293928552118443188561567249560169618745034989485885590666239171526841311895405220276282174593670946814379613152611169915593306908511882010448963521245476388456595479416721530996417321975801468757880206616412605543338707097332404485303708716963047392854271261933422275913088208571975798523458294976731669828030907815212322754345093769228480144350041399764467392572771598955412506482713005996175829055450355467234657295813362263686428029695914790416225426677624599192721681064203783685346863306263269596826343517351459049914888019279782059016340529221103073125121196357179811250600072495363820838191636863739565347444529654882443587447223440325693315621031540614189418281753009344883284408622065884964101396921400658331963985217502921758325123432236195025701476088972692701717521009852769178612077644977108128657724727277245502828631491218545642887640594947961132136197122132721201404787335967437508326875397543116498420248064469719955129415663750942042512248300863334122371805794093023085424223610048649923016711671686053311608476194478205809776430399923115176575644764876968541916767944808251685320372746125517757967469343250378609865347763809127042223060253785950962005850528875969275539919724102533357080706223369278113194723799396447601621220584812171313422287633006020694451903511082553917121517275835990869343436166263928151143524820295830970329663959747804863753296825683000524223426167112249917204025485492134411954541154981339882678434346615473450945841978515198554036040737499634516969361526634601455698104375877864003652555579108034010593910161)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1077383119425784846594552011142745176838210668663708818046639792683037814861880168433426819013680946065283,60127351070439651250991013310727830699688056318774423466784690749302826748269662835022787531208853858875556867973,10055266896298022410346701112403486552936342090924198739115547360487231508836308789606261453230089742311337863,4660951429520617020308539858290421063817619828898165455487487999094988818491814887086313130965864715686883208,4660951429520617020308539858290421063928088212012721714581710010295054279239649063852943183173721987794186121,568963797548903444861882306920217415030284205567959193674525147741095493233505496816706675011508647341962,69453588584284628125835970562621242139725071168354825445783469361376118264111453117064592121061814155,69453588584285623500809624720553954499019579868854616348987628701363319661494893088147724139766067084,38182514110632894630367558519115129354793941638333771411353501689682631479125903968621504627593296195572308488077,38182514110632894630367558519115129354793941638333771411353501689682408455337706350804557948602735853744798412686,8478221260739914251339387663618455666821205503443106766743944676493981710131732458655325993676687,8478221260739914251339382583717464855629052833105456010157054627088681037346903279188668395401104,8478221262730057129443889134729534166614838025672348718129208059954665859762804785044139815317393,76360514105272211220683451775855209823452497783870203985494591048625969483395654241091862248241388557668435734418,8478221260739914251310434561408135806773160086853284033193737130922270896337038883186690112991123,4660951429520617020308539858290421063928088212012721714581710010295054280569201657423307364985433630454165396,1034939118742665313883981119665059637204604070294344938662321960224201265273399035171224792981,8478221261735410656624312095868757016254495980964247337832666491670457045286199782605895317434262,1034939118864185871169959783890982973600532163648459050660119911109781065103171995609835089815,38182514110632894630367558519115129354793941638333771411353501689682408455337706350834292688652525304657603571608,38182514110632894630367558519115129354793941638333771411230869118781114455175034788681387037068474007839284768665,38182514110632894630367558519115129354793941638333771411353501689682274629086449679872692869614405985774166192026,69453588567981377546616492543971852420688989937495018759097308073864195931547401912497429014397431707,568963797548903444861882306920217415030284205567959193674525147741095493233475789883131742668743883468700,138898899244981997111905223568430736044482203311275538212544505147244193573255655365513926844317020061,65538393181151110287984908979822506956674952731031238862679270956903724142131180950470856378032416486739796930462,80569065710903095666541050932119707808159231777579903010247460780548914075237920926154481223058552641197428551583,79967838809712994360201343899341637529151057045059373123346394291836668564808581164627774279472051853221253197728,9706655106667531540581855911225352150866079833455685511245302202926958772617070748213541333685995284828630945,9633263150955849252210309642575685368760589753802300515285699360066577240582239234355300739986471262858882978,9780047062379213828953402179875018932971569913109070507204905045787340304651902262071781927385519306798378915,9486479239532484675467217105276351804549609594495530523366493674345814176512576206638819552587423218919387044,9559871195244166963838763373926018586655099674148915519326096517206195708547407720497060146286947240889135013,1034939118864185871169959783890982973600532163648459050660119911109781065103171995609835089830,4660951429520617020308539858290421063817619828898165455487487999094988818491814887086313130839761724681334695,568963797548903444861882306920217415030284205567959193674525147741095492990116585200254546707974447017896,4660951429520617020308539858290421063817619828898165455487487999184235359417561080119087891113309536346288041,38182514110632894630367558519115129354793941638333771411304464829549048898395381574575854437003825856167119269802,568963797548903444861882306920217415030284205567959193674525147741100810388867650622146149454121231560619,568963797548903444861882306920217415030284205567959193674525370868334847307260974950182545367839262486444,38182514110632894630367558519115129354793941638333771411304464829549048898395381574575854437003825856167119269805,1034939118742665313880447425535502868545437475292859101630666992430450027357155822768639553454,8478221260739914251295958562496564015996445648667150554451862595992798463517535778116666656927663,69453588567981377546616492543971852419042882753881297342069658386373572999837554886902064981601267632,76360514105272211220683451775855209822547872086703671208747942728245595203291982485891545341683126182606614409137,38182514110632894630367558519115129354793941638333771411353501688586282227339529162151794324065523589002849005490,9780047062379213828953402179875018932971569913109070507204905045787383874087472687931028404128419423126138803,80118145535010519686786270657536155098903100728189505595022597108905452376257330196940096994971241301283090575284,9780047062379213828953402179875018932971569913109070507204905045787340304651902262071781927511628893799952309,568963797548903444861882306920217415030284205567959193674525147741095493071157088304664764240137900109750,4660951429520617020308539858290421063817619828898165455472514183177603563640413921537852207755169897149214647,568963797548903444861882306920217415030284205567959193674525147741095493071246222405935408789134277455800,8478221260739914251295958562496564015996445648667150554451862595992778658895349309201471911342009,38182514110632894630367558519115129354793941638333771411353501689682363853847309127298998047952827165443776163770,1034939118864185871169959783890982973600532163648459050660119911109781065103171995609835089851,568963797548903444861882306920217415030284205567959193674525147741095492665568320980884970798220847460284,69453588567981377546616492543971852419042882753881297342069658386373329640636499377622888044979924925,69453588567981377546616492543971852419042882753881297342069658386373573029548115829751191579180249022,9706655106667531540581855911225352150866079833455685511245302202926958772617070748213541333812104871830204351,69453588567981377546616492543971852419042882753881297342069658386373086162585945361113637052412440512,8478221260739914251295958562496564015996445648667150554451862595992699423477213839633870670114753,4660951429520617020308539858290421063817619828898165455472517106805380772066827963803955266582238829926789058,568963797548903444861882306920217415016799295519795587826235087592309501650181526568160598705767293497283,1110982845708758872300775971906877846483476824230572847015176575918337244782513943832511694313873228279748,1075146929833914002445119207634760663899725953234500940772994423646946927895151515462703483435803119562693,568963797548903444861882306920217415016799295519795587826234641501166328083040025439040240733958386593734,1110982845708758872300775971913210336791584102316819984213932992311470186286659716904604413539693558345671,38182514110632894630367558519115129354793941638333771411353501689682363853847308883712007560077771410522907979720,38182514110632894630367558519115129354793941638333771411353501689316988444514583154161086351898700655612146069449,8478221260739914251295958562496564015996445648667150554451862595992778656476907212032268270940106,69453588567981377546616492543971852420688989937495018759097308073864195882017710492428131781394411467,463011755321745763638909088735206577339041730369607332119803801001575816963449740196102213727328887693306693333135309,38182514110632894630367558519115129354793941638333771411230839186130920325381728003057378002722091054785364078542,371894615992583530460513812586648362918987810101106736766090592012043562376048225368417751006382311043158295439323087,8807608129509460690444832490096807614184290201497490681135539202730775627430818860670914538704451032244662224,69453588567981377546616492543971852420688989937495018759097308073864195931535312063843342777359380433,312791155594304672811971039388591139674471969901230255401406151297883351954329130343254144336461585924225892897370066,2582562669242502914486982371078145318742509214380921280343317784225159166635462280422362050344728501850635868896957149139,38182514110632894630367558519115129354793941638333771411304461828354901361612442668854265666071970949010435452884,69453588567981377546616492543971852419042882753881297342069658386373005092372280008046978291380367317,69453588567981377546616492543971852419042882753881297342069658386373329561404709495441766618620866518,9321351819491236709050132401277901781356529574562591110562183174333286673985432256352304947367632678521253847,2562385146628543879675666754671338616213274377430878252243380869954997011180796357574693360956678831251777286442426937304,20991059121181031462303062054267605944516649068944691403242855010364206419933196012505126207406270638814575393255615027589081,568963797548903444861882306920217415030284205567959193674525370868334847307161932490828177861290479431642,69453588567981377546616492543971852419042882753881297342292785625727646685983789951254041361012338651,4660951429520617020308539858290421063928088212012721714581711838153399069141163016618432358324918806363877340,38182514110632894630367558519115129354793941638333771411328981761028554244495667239220668908058676167094019665885,9780047062379213828953402179875018932971569913109070507204905045787340304651902262071782960547311420044324830,69453588567981377546616492543971852419042882753881297342069658386372842753858823143062549933798305759,4660951429520617020308539858290421063817619828898165455472517837823819271595501240128023726254814798465314784,8478221260739914251295958562496564015996445648667150554451862595992847993208955847413899659948001,568963797548903444861882306920217415030284205567959193674525593875786832613502291409237457724449874882530,568963797548903444861882306920217415016799295519795587828062499845960881651579213325597478910728136142819,45397291991282169646173932755579634281665972952512220337562827795473526897904225976908769729944232297512732569572,38182514110632894630367558519115129354793941638333771411304461828354901410618420417452544068289529647426179280869,4660951429520617020308539858290421063817619828898165455472517106849982262464132797077514578183290475685982182,78915691732630317074106856591980014540886751263148445821220449157665757675665896736477570799447136441287078686695,568963797548903444864311035827600427271081597339402869219042382838100982810872473013472288604660951003112,38182514110632894630367558519115129354793941638333771411353501689682274629085120208289917467637369883666690453481,2562385146628543879675666754671338616213274377430878252243378258558075442302268727814324935241082902307646909023728545770,20991059121181031462303062054267605944019143699913754642445195703813273851364433849174921599997562250078556378962631673884651,296512525733179319312382894953692182692842899569513585036515741743554988907293514817598633036154063084366296153620701483813154796,4660951429520783902469729414464982595861796486479573613889928829632109961591474239066087434021741399701041133,91052789640353611266256701162333485896841674006578634816777153354410286291097499427560388133763788782,72301957237440753163199202734267691933663808952455519631569816016268001708714716741900311101408177914364165206002,208422278910346091476844489741375764617407045441381537784147537008507128792609818854106725640334815709586008006622496681818218377603220353023]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1885215139238674434102217111357408166914710992965848428905298262261206869657086516069119994797398239335730984200258018282297051156265392146916855345922809367487174843822633117468836639584656508200699279894291104399894319986420940378818440866550426710853383967971635346308031056175120822857752258529427344953611733379269961023149928751381468039246212331930255458823357641860887908743825364677076084116537802019451338901255597005002416738038098947605976469920931544399430680933279844573464086729203154724879271238363863605437130428791317946249788898578670919866051187072901232880825202483081901054572467210141296957463224004992724267049278304099980631814498316923560275099075523021211555866259092220964893342282761500365821773313116750472617273022692392340048159262782847373913931699658503470250295911481027914619701904486485963481325789219030473833831136976981389189826324333592060861439015659871488244984397107133539360498121829258776864603704391621849222646780965774434812377531476969994948480334555507417357747902068684502036687805527595372543946808312107250328416502730561493508352213174031899970950026138998261894086650581463265203897676390334637738857106122276592649566549440858136511267392905001113534320007660773535325086079146819771699766206557753317912067111440781381917568904278487795955616583012597275216104069535809584133215963393798381084895764409694722708067689496663151048547812368115960100449602409025449944885926242605606856680604950878681192923251495711066077555308177204215680513896670831535210372717990009329525332666495346032355253734626838414889203960936838722045148005625593391147413538274921542456183374632131313819539026410969143703863787283634778869093657561346730769600155672205229576389077503655086373367925617931729364991108086216829994135892540843517160717350774894494283244488815826459006449776119747611617746832697369241997277568154182065712216449216071142464993681324837914572071213680739311325497754556456466982094027671742136109467642895944946566095542329635010902986297464513533491771807048895847842551296040456548836966652784843384072549318238090664205838004365203738749731012946259340630846660294360953919956151260476559417396180079858300320407463413451218428695412902537629127723464240474994187950644720206771837226400098938995408992083806289379553173515965677815260383044859446206796112327202163824578547619390763054583161834548002795373274567719942218312514745406713022785619845774753799228651718231157589649062464541154884160095643282734852790338696440604578065822437652109402045773593822197765562393159845433589097178442736298601709971165549284272996775075037459096003657231109115752049148577410893188985201246786457545669995991082500948008465789544387478654699471181228166405186281782825901765685560028485903958951922400238917135380271828208665805340395281157350009729808160994201520686415250741736083548287256730282021379547714096351046240915855475068472879303368610953191380252499453025838230768041673859183491381045402491306440019964626264479005882805286420573078822949236550718246850731491577985993025340872635085241557347398944053548808094876716269614738967159194619502180565805985649131280999416972830629934823061784439849190383304558115456457476711038969984388797748937905170726885187252549453684)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [5538012339048135713849898120856191318553680125182853491540982269295033577770201810693246631785239841285206861065165582578,1110983392621605205557985542559934170860723535440020824998014702534020632941795074426240340071788807565608,4660951429520617020308539858290421063817619828898165455487487998738111549801058928611923437281552823604064580,4660951429520617020308539858290421063817619828898165455487487998738155111926199856590083743077075119803314501,568963797548903444861882306920217415016799295519795587826234998389328707527688960425287508112321269576031,898207642114713805555028525918596503168375921442661839090317786933469731938355673107989165133903001924007,7358117004203735495106793684228803535709888473865874726300654971225063416797196804072160152087011577909326274,898207642114713805555332082758012698500846232689675688313054365341044352961344733473814671441594194964956,7358117004203735495106793684221392841998700237358766183260098945122454137778595728721293245505858624689385970,4045165139252665976127546113074287838486887634686899040130239818106040891351719119578568539876189945256717177420576305663]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 24417821953478283340635553383194337743489601796423754384502550428054279632861142250320271235448860507664040092277677328192327030470853384186412135144599167558509452539870704589824534711053043146439908398425277857283342621565525317546741573181187136385397820964017458726200929932931990826826562624819855365520124096930022532377130629887230401607225994561049585290747926467196660803070480221824282613143625689808903330215294281696394504778207629846482785385152810372673060445942721724183359805310905740964161445786022821889646050218290294756499021680060948844204008787690882172391229691690519120414060231172471429684933186840386061731880691473520846256854626710257556203145965211654203454815466609485612442105089952403314931655244213316052360783516084421086439064297213067312449558099901291241528551491549915959517451204184431917441879182819996689184415680326027862912670012836801670475717441349092766937624466228662383631185989260354793154705367560306129848970005584990685764147024344218476004007280171713433519138652929690827398271941749177634443191946175654665328032190469148920580529175791376200296480767292314062163742740458573221923924627868819501602007851144591527957425045742144896974827688582694593993114770920247874649615476763708385691596600793192384926470654962873025102525061004204720454512285357370200374790579685794963957635826006891794623682278044865613519236072733909964911954436385851263650966130271572260067118132386133840236773998981011240765047447249418917941866611043497527595243313635493109375664512646358366605709731073784944325254423473602381104118736859095290271621970895856316978127819023976626763210123347354333372430388019873693652909860595403928330505322450168411029142546000915604865028210600790025394193694410681378843497156464604035902929911964048740161845370712606202069177153927515536747935086006956763251038558598365292340564535604299566115384179507130873274097479391349173188518070431355421602787219555913673751344125821565002901336029047557469492538341451973937811182613554292906000115109648313175111019666467877885525794372562192320795524017166064672453716681641647853654386744153756605326806407642664210361834998421813727078538012364352563068237789208730320441625872920585248738007090459267292986116844085707946478912426457495949270326615749043310893056824914741092797884763041792131142722653656646664371620367133792334599516425440082456135133101219719134452738322578876773611661126279342027434244372972375581819610170236910265561861723088343377409645723900058401114737536098517194409526969638268273773941259043027679875612996765430200872155045824846841412955229066404993864727634785919125563637022282185487231769534943462312242873247638063872128977452366454854643637365578518412748078473999079761683576906699985131657580798769201083420130564608631352951474291607501827592901046587172)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [319035490562844057473714137451725632078,1633829188361901232949241550159950070118063899415298410153332404924852949146810096129182642800,329669314529127008577261581697711354481,8478221260739914251295958562496564015996445648667150554451862595992798473189532792973645345567347,568963797548903444861882306920217415016799295519795587828062499845960882544124093848144100426029000143478,4660951429520617020308539858290421063817619828898165455487489461221047009635948388848751007006425369135919735,312791155594304672811971039388591139674471969901230255401807885841878290155351251285238365020131950661179838979748473,2754042663285702629656811141234056381770392121103123195155044252716323113272991473495653579740707486959933354845403198076,41038396957653934774705313526961586963371743114355062946453275342609494241914364924054338983521755854494039650941,611519768203108530859728448039576271047189318636621432766936274379920823196961000223414540271399053931139,38182514110632894630367558519115129354793941638333771411353501688586237625849131695059243935540559145781763879798,5009569941119865105174252284642221120637267369953415984648788400831028401988252530595929259333160326465172426,5009569941119865084802894717646678096114728220549093933436568550368835110025371036701215499301803351173346277,336186547877101033674386099546770022953821352800408744588402475816945861106372140618830104900349529602582381919843327]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 34129126541606746730174857070868547393698014237925717475403746694622286188987860613813568391238312145290284022469703300553876837747666881324796886385144283432197917894856396182362246956999111173812766562314475265342788293337915648765368342421391592398826511780683919990825953184054687367273883521140094261436399103242880770455851710706253137880315328183323422487903376456330706159486099868137994164798300062833515507783706067603601685486901818394060956060620246656011554530000975475172323245394563183977993888533737147415300287450602490456580640231921459007279720660466762366242476278607356686458127961520707984172639205052508344978724264167352355934995696609840505555813840933875640819376174532348256915935190847142793189822191342807563851024990725566866139313061256064534452830911416855997358828375310640675357786671634829538215477236669561139294805373776358493465931127951313902731349201804352012556606721330683486082992217957026873354018641709624261965432058177119282472947746869219313815951953520206471277805367358215008797914902017600194473628453030262046920610306837951312697125114777373554576164679159563184242098800178271635478556699426396555382489997742340385885393639980525363144068069529872884584929480729853123569468918708684862428631620165042597935093535296037211291997771409385898472984142027856744865295668644963274072724046611633045827254115300439336194708554514210257619420234776954048514884348067572341234436555561635142919030948246344411055233546662180372329805565664695630323696754973819318817583461479978877999391815624057386359312481052268321095821644091107839635422521449655839182985685203714503003880441055780932704791607175737273705932039981563584765357254847976174914201333267358111885797754779777131729808425383852240558561043025464264644094331130271889083462418378686690708399031183292930164111794526370110919274438122340127775620175344641810679566740195122369057309577686583687231867523500605925021110145235511941719190544205042498169855913799913112497216658382157318398866037332541995667458797190151444270723016517435432565924431772434305250164833854547857890021549008451361461361364833388969247278920464286031565157832460459271266622514174744958116395586740197262513511230261231197713852677839318333746752333883768229546630965776708485004086902026882546574785950518883654745683380683411007127277648637040647443939077142745933335101301351782103480661627813702556698129620521643025873722364137794837437065199390680327312036998785467526684334191245563748530222434026722260441212104260182940113533876366116515715613684788276307934227344778716462697371040787162020003381294366027919578063686462097694421168212823168956086637385827911115320959565810239265598513494893161631810928759195879778529646495503634218889997261482887369947531112976664116807816194578583437496749268035219510223869129367565340711710264917351878685)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [568963797548903444861882306920217415016799295519795587827697124436628156814493939639681289387172486558787,69453588567981377546616492543971852419042882753881297342292785625727646765216790234868202521059505239,8478221260739914251295958562496564015996445648667150554451862596641934606037531972013183381648495,289791500505637215537536064767609189491,17082118707078541225268892902686289962697508135500077952533921874660858574004337253661955440526023622918156636564969353971152978456982649,2562385146628543879675666754671345081658210962579121379830257194408095018515014527766872358930549728838824850700476986558,20991059121181031462303062054267605944019143699913754642377754692701511628040258951952132519759048308536691425779756354876614,2384667895700221507791916582651062732854211742231042648987950358630974889312878361903808145572120658221994258197795597354140562470144,296512525733173160644583766343296681307787702307624957881233135682897976013278126417355975692694793158923464796123030856868672779,38182514110632894630367558519115129354793941638333771411353510673167463849247184141383384254976514640752773543259,8478221260739914251325813198233003621882410115686328871880393765420301150171912503773365616620992,20991059123645761180544344168009628572765795060639015932057291870980338566676601563927874700278376202482362142992148505671105,15083312215265622276258252430994277493224961006589803719812954474435414084891573181904819453549597592832156880737234602669721820070000068,38182514110632894630367558519115225697431021171382407027152840594914202889569676331505099794150335731083501483461,38182514110632894630510161482460890979443645387885070432063289386713550873393735603208538864615199978276822037958,4660951429520617020325947264367912043132079393295475670884784675623850992090787655070387473538183981453915591,38182514110632894630510161482460890979443645414851599117443214005549185837143595678865614230618306778833826723272,38182514110632894630367558519115225697431021171382407027152840594914202889569676331505093748193000027036502308297,38182514110632894630367558519115225697431021171382407027152840593817541351127936438800308489314721106638277817802,38182514110632894630367558519115225697431021171382407027152840594914202889569676331505099794150335735482621736395,69453588567981377546616492543972027665278840088617302221160281249136275174547184599333986848877950412,27601649082139507550122139777122862257917553717307912327779265049203145300839041104985393063899969625000836803496145928173005,4660951429520617020325450062644651562192928013573960189000228982004645653179796711600907766842995151388915150,38182514110632894630510161482460853924164954628828851817360807377517936968876795472742046678681122692429370209743,568963797548903444861882306920218850633964258005952939795745024009260578298087152315731809036854028776912,312791155594304672813139242864319618903602343569748124616041870930327211767177557519569577623964632370346925458830801,4660951429520617020308539858290432824393435201584766482806743236639261167021112134027609690670320432198038994,35534320707622490939377495389025489475813094708392404450834493792995782839933610270881005510449980396870123632119034098595283,568963797548903444861882306920218850633964258005952939795745024003816060427371948777977825434168715228628,38182514110632894630367558519115225697431021171382407027152840594548827480236950601954178585971264976169518347733,4660951429520617020325450062644651562192928013573960189000228982004645653179796711600907766842995151388915158,568963797548903444861882306920218850633964258005952939795745024003816060427371948777977915525955156293079,312791155594304672813139230635638255266515563918960088211046014410686272507336952424995241291201406300107019447809496,568963797548903444861882306920218850633964258005952939795745024003816060427371948777977825449564562372057,45367528243377438646954872977854572016041715282128999978990437478546099611753360930233746552150070989872469808260073243391450,43633043108258207084708293162310119423291159326197561307994701115899866042485010039139125255634105575787496718194950656865755,69453588567981377546616497971947187888725163575344800583787310391031301251567583186057522880119420380,69453588567981377546616492543972027665278840088617302221160281249136275174547184599243910458284029405,38182514110632894630367558519115225697431021171382407027152840594914202889569676331505099794150335731083233048030,4660951429520617020325947446589464230889116876865234446565908844635574180101945829563775843917203423027639775,568963797548903444861882306920217415016799295519795587826234775370979708840145227718481818780803228874208,38182514110632894630510161482460890979443645455284937501772488632575598785758621481371422135289165399091310605793,568963797548903444861882306920218850633964258005952939795745023992924366229890536237005988364678338819554,4660951429520617020308539858290432824393435201584766482806743236639261167021112134027608952638405905119032803,4660951429520617020310032920802798870583066721434776678041878078275705335686682352093172558775061258021484004,676026896856461879132067641706078041815634780906110045353922846825577082810649517671739033284697613153153589864150501,8807603649199423508030416731121042860806973063146345272801159998959695347586828757075443145571275884401374694,2024933629037126767039667952545289443854045784099481842938692819652143219381826902481443075559,1113222590450936674024595785676404520649228045237483942714130429948988831511541141715546904765911886050793,1113222590450936674024595429939584127717158612149661754737606775617175536433086827041852189978789995984370,4660951429520617020308539858290426492013555035855329256268500574420724751905514861867581311088367128790808052,7703136018211996443744284647221620079120887754265187162942679306708920247270994800028377154830545941490188883474006695069669509449309037342589242409779147683327]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 89937369791893407027909281201776158814329808468419547399856612379850909261532591806792980434767420523208793545138972860815515786959498499891329409714809023435899101603988465184647176150775120872732484196569778816891490280916255248997897711014215509678024610051524636276887653175825549706959457653650523255712656894201936387922482375127804589226191932258738596435699271369294496344225514383816135225594326650097854143044373193812004747766591246406029615244638182789223886892709090220710155986673804949518384645366927723600177872354960382245468616417224765905512154065791451764974115583889156274154731745160459777312634587564690000145905006572597614829301952269175009785390703055402043471586161310308001741884766022346426554171216902918035898609472825246967680402626030846553282073189725615881798413387134898923935721224885081894506942316540434680828196553457345780585943806476160846308237191983997363105081555413190078002511531575028344101599981773645268500107521489661843276607141294446205350774680512860290100884380794396872529116400537688904147244957902842118061173402797241765447061678330483112265905261847736977309053061543172077521349290147044450661815917361797066773882839897563977786411013725341020393509852328208315846771485830781399797281541652971511427737246102001803843159749123920500556982906267660727037044187550986081627361044405206554778911670276675231609381675525109312486857094333709363653318422830577308194545272699784458445309885742002597607194057136461883941760953386942291137560742611047972594038432905896523412350922111623658420645820265025526636569654641277795406122688849721329577127597247303222662001881606537294938335966756676403012833431761938053976427514770918968897992841776644516530504546311793969828011824157416585723721942346274255196315141842547291856677779012641824881371842617663439255013753756013356848932520075759373338107509611827101346769563928292284793310391620161354248509211511867723768776908981474343632585568024102283843287184815593785745135481508271153203324510418667797892016725925048123922674281008403533318135670159985991249593119337618061047147873091586945711712371102139138428234775581898357478509371714952391026937683214326369398948746532501017566822724204614886481460629178470171640766237319397791085539317419739603452582516524844746561998406912100769191719597500557200165705389283948029515374956180652038475261910275117791331997048385807476249336902970192685214704856698298591942776266885808861042215850533764448768086687512605015621686105121988196973908787581592468530507455416037798787288513019721062028946205737038631992664165223348179944847313495104727615029268696229064547661496497643084424230362025178741417625618805154925538407178893409115165881714136811904463861704564925961962972794144599558673137916135560389788551445274216644041850522658569552417828060454808626446658074859711347642403663285194094732772004606377637513753642082228149833170053412652238667984659780392607117232317621821371284730791039240505173579780744594081161538223842)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [568963797548903444861882306920218850633964258005952939795745023992919047695274997274866984541873617614364,69453588567981377546616492543972027665278840088617302221160281249801213690993300962422597144444778021,4697654129345215395891468453364345234480784445894149356160359022245030223088455694563189739320124879447111454,38182514110632894630367558519115225697431131639765521583411949789644792758777843886402289679108945062432545552163,573444107586085864751232799886683426064447465974808580423355442750200450654591882761149957625605559269156,4697654129345215404044088389617349773220101637719598884096368650646899967180642510944886071942976737892218661,4697654129345215404044088693174200949549497272956943604373756332090948889534483104125037154860160232762488614,4697654129345215395893955191333759948866290721901494259750159229649444122463274317869466973003880732140091175,4697654129345215404044088389617343440840221471990161657558125988026939241478356108726540164106351305142941480,591068576128544784188575245221981600208728822921924148407629879068494642866974818207481643371166670000213096438806313,573444107586085860275020115341091072169609250535344795602545425166665681837489409012453426417860207556394,8478221260740217808178798779022971927592863355862450987997282410395860385296253952072736445675307,69453588567983864284600744929484535140657602186677704781981840296476677154114923596457651156098856748,69453588567983864284600751261974843247935688433814903538398233429418181299887995689176876976428922669,70000501414317121494171397985808912387368811634655687620108455979864836435245517325103409071678142254,4697654129345215395891468453608928886432528382680124676922930387560481140193206581950484234189414353002936111,4697654129345215395891468453601489244477932291214241791493386924166780225316898781733699915238432707237230384,8807608129509460690444832490141279013456929549643071983279280660217474254632740174368268431370344890038859570,307606752967838851392222751110707227223207239208145309048299664247573731981109,4660951429520617020325947264330856764109955632590912454686523197575388194540983046480755363095653662308022070,8807603649199423508030416731121073619516293888581954520262890239578002291950971042486657373789275090858391352,69453588567981377546616492543972027665278840088617302221160281250465827688885758898874500674584950589,774433390889104862381371884909857977738729138164424980772308183206095468795883505315431089580551028007992207439245217087442000121714524163258178,371894615992583533741456857151115770075832493554355533319712391891889477279510016286285006467640385341894542152021848,20991059126108386696266122799623723763042488450646740888291933262813690213729138297689673347703749012234068409424805921666906,124306776521134679143030111493982437867677009319327485766435983839923640623057001274204114691830216898118363717876859265261388194240090191710,69453588567981377546816597557657636274455919754540863895204091351151941045109860141722235174148749250,24957425206978513154314478818998873202952995965732998247119373351015717771602766299928829385958443099951095350916315084863427,204451227295567979760144210485238769278590942890554085772367633924977984103539238017857252683853592831440378492669346089418209222,69453588567981377546816597557657636251418052409459069961828530051546481399535042990979251005722572755,568963797548903444863521567192331356171616685338288701127299318182268775625129721466502040892658665240566,20991059121181031462303062054267605944019143699913754642418230816213077366143483120378050245394767201408391697547743719438328,312791155594304672812872232253661403744309942652911701497352819786627717489470833901804204985492321448321088193935359]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1236309017795133739581934488993614524261950463598415297933040475929308273107087747353346220968811916709431353820222230955636046338587182711489147546735330921986549107158975241174348665794362195681109858173914511074280399961610290089077162458790635959653358479419082290969055532581475655120696426488528448380883054211528643517942786007586015541760160753011619766342798810565852360544602141586642099480201486701854050746507996929290269348438524788579109272350042425510991583495552519460621245803995544032756429055238004332811375588303258155134106724742237001449268231017904618522081232476749747990021216951847137193999982919387712057179209341288959406870809244526239763703071840513417507139506115746582071498434856630272939947801003831938685404954998246526688299590869973045867871316867507701289040120128209316324770814263487146738171084016562431879546040888768524827965074003865509365327318627815603422088097397412274373869241274577448733537674024870169415446301463324560233962401011603205568951582773339138997407505197595095028445966358038557084835172443204764917127385147199118989892173741610811224341961242613354468396435230951006915710275269877321892373241533492879971193399310393458140495796134364547670399426449497607107922210923463676590577739297152904514415153789194742539106729064249060093192987837273345979446673350236939558280852934845404589998850318386918851862479349737870183050672153881784555065520930703829656784375557581164036099693543376492308046386564332776124450260640119072728221112803798804914591556310282877653859081013626499384778154024096687717438186875086951293606680304108898964846218051384313436508233001755176626716432827824396653478850435951388694730883081916222011791124515562719090874112320238874563572652799802805369006513564073227469021810882254693120463312725411315686397519534395494761396115774255268485597736608246703119740569201030192626186221425522970174515689201383610738147726575178902383993714426030471261644359660606924597766608579821106242384523641087695146927434878135482475136654301373634112844000900241486405707062002594366299000977808127313775962024063475420259987760104861389742080616017212991989596638475634367415021411142856986113521222190133597179396716394031350859345920445276230369558909926948751691430908927534983848412922265604623001462255046170234895720234636206173610117594605624697577468738039963621752258880629686607287314532777055661381820735957656638300531912556449505329809387946199838556832313292910947195227756137648265617301541132029513021177307135631590587452818742069300466403056290529485110579673557210008925342183420783284863453644610171818388107403179969764172432511506980874476032906858549884924984282443270272120542500977219687750580075322353971120872720648061402052632059214935565403217604157657742388801442885050947780097162160275378850290393099834984404478399157116535670101968)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [8478221260739914251320385444050004425221930225764046626199771734807920092716384832616209718556752,38483182627596004523175503143264220295202328505549544451550141608611911233874810170525334754908524940658399623249,4660951429520617020309535597566389083940870891038302802051146067621438802598946047100385062973302865603442772,4660951429520617020322466183934591201044579637352431704480723488770338606124009949517954753368997818483718231,46359112196562811545382748947373475157399072181189054698732477623650527390468202570069308662741093541084210376592352677574747,371894615992583530460513812586648362918987809990638353651534332902844446166120879525317816868652309379101542672611422,4660951429520617020308539858290421063817619828898165455487487998738111549801058928611923437281572614813366372,69453588567981377546616492543972041155126004550449345150803632598098186469196329930710046076955637861,4660951429520617020308539858290421063817619828898165455487487999095005154704532318884952027218869423794403430,573444107586085863756282770184266060006701080615964866534715486773631541141211722794362051743873618786409,5541661620029561712164250542820675557788031168419911640187821960543971758911498107488183783623881020764436787,254543404386617857594324542622063904444836201302708356865255860606741170947909930457253459857625780420062207124535465794292791610,8478221260739914251302292930106673769686997259356439140597698299703844414226983948829399669914027,2431223252118854972707323513276359366801530435243548471706488176280354611938752693959477784775495650165858632253848009134,162265202058750485315882304928659571208077496868341941949991308793823367734734344894835167724302211331124536219579025617564645155784083225013,8925191253242001990347982154873271,1556476960050412577033356497260769875979737293941488061,296522606866970267925816058334546903848126225582887073794088305904709079850914996280159164924456522726892712909320305151265847743,568963797548903444861882306920217415030284205567959193674525147741095492097581615451281761840288042695104,312791155594331550297425559638313702133897459494489296428173765018513647805801569976338531987864805610893379815717314,312791155594331550297425559641795025630563145973668034918926717343085498794602116477372402317233310864512118518036933,103941041240177679458872798171318953720287419809671440512069633393200815333718680904571599777778445494367980178225084495993474039994385337447636944402886,1329333845181338313901536332864791254737715203399626969328250517386747031312958562815121042293250198040119218321914777030634521801681005822720461,463011755321745763638909088735206577435384367449140380755419600340483971984296784296106165126063416805788750509619671,468108834597765554640125861166086545774883832688502435167972212453543149103912217464426480294808646833756647387064362162608860133753773968395999002230871675499580602858,4660951429520617020308539858290421063817619828898165455487487999094999710186661583869536613225165911350163947,11988294964886315202834246764436973148138085512613034216858176248327265126326060941692664597067227426274771541145822698544888319600165026037036595699,38182514110632894630502011845493040662720002079965880138421990240128892316356251695181182102321469205468722346485,1723345525675856762933772138998,69453588567983864284600721408995310284892676084512491947012921523701795807320927592354153784271813111,8478221260739914251297769801620841105803264017754537269197183930396801087522965397179199104596473,19554471370042137145224853465020922,69453588567981377546616492543971852419042882753881297342069701950492799399535177881079726894961768956,2528846719794503873102117958503337957356796381672023795009870688477054817428707580843029249035769742294183492446638458802834797345279]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 37105205425868925472900739427486405462888436637930497285604080255222869191292767927459439613609901245191370543789981553324830321238459390108253776483534862251076164948335168667587790580623132148696549113074837754211147529328848339203543325168758674128334369386649702417850989004500867700449743744028428544817460355601352151732745082204614351588199353413539266818824603597515746125205557408101174466353220296498666597384372160597745014938838200053063721185663169022181392781419050857206990218439526264548530926453282448763700233178931131569624523312779664612754899801976133749666473656234282253189045886280716401293024576839160390857606811569792559802781953800340161513084432480207455962511097489790004340710666372854007334531435965288274756131913326513635731845368135492580108618231599873266150785741254049327734390049405710701101620242459010356634883791112298156276561766928836723053545474593467727522012538331906806611670222249405653322845870516727126581937275892984270940742211715551816696105303044576029059559645529922333756793832026666898792455712397419248088060988224815227562841068157276919986471014311838209470591032118077251040128800002835697715089259904454485371719030777172596036550507177539494722750838083290714186310934513369706825170540437630526419074991028515990414414783500884238074204141726365318083423610896038814760756875407140426346295878442014914855861883074799230623452947933671058256092704135185718078463489193628520643024361611279626007000427538501425895693494495164460264294591642298823015951113462079137744328937349748803751246172371249469369689423552734303842156051178972089673389379818870474462387000604562110809081763975475551572600484216940180638327464417430277738618707427619633418199679421253551884178664357397767846267698480467847786113910866289444839943810939719492544692543976773623303323199657932324628325919180794613076207572071004475599649429165760209813740028035083000185932845179833556354033952585567685189810573311217623430454939066185719510042551427060449634861406943459766243560043084692719950700451014285864785077993755862930883713510800532486993165656421938378518802114001864593848786878706692039182298736505394454704872895162845225209264854699234253555061222849299171121230344257688501117502019215036386278561764089748965931503047474345496554662163850897631225833302897384803246985980956857682240593754376238303513828575188904410566870541769424990136927519121010949959749644840763258180788167322737427289757622713267487814842927165216353292732361144776563620085081856949504003069801184265808519959174789815930953769129102039375296987773428691501191855466670582833340139439951858230353354225888763872206855958669094601122172720401471934495360682777907659111033680338120599844911905569462457395231754789078897599199222527225590495810805117038578020906273105047106512553138120068244851614609115497623361719984025899634572)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [8032477999572977350579135126288902,72151925796941501976124067759055225058899845748721692973428325938450957846027536474954683828962539204464129194504,379097091096466591317260263560115705918731826037291056569955096628176183011370220907690526641026701213569369383789839291705833994,568963797782584064920872856061340692694439611539472081494427301919609702094082949882536856908484478876443,568963797548903444864310983945505455578746599016134374011768657441573245705544459784200216696371458194250,72151925796941501976124067759237357716239299102188426844732161711210379387632220055644365656923742197047128865725,3723877189607836872532012284899,4660951429520617020322466123226188318990357430099611647714091720996243126347173629731867348352806053830835179,4660951429520617020322466062517785436936323963866427059479125888688758141037645625627916654971543738332068862,296522606866970267925816058334546903848126225582887079222173786213461735556207633306665121583368291902701666923559702672013638655]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1101048622990493872543452589580757714528273265059906634950002351414726904525273491480700763951107183352883130396178211637546455522597636117087941531636296977678967872151072325127446355403602467709390981525026257028782069140388520312344435053445817237591123495379359682567566371415821765271360156050434734799161325052613625301260667831087065816132132905554929500735322238912708184907695479587122500223154841507993399167589283178810839765725146191615736408859558924158848591900278732142924915436671392936970046106826571568570850684792555907442154108018998856682537772605964549821681558599556579903040591263776630374088028831613584313170663084399799973259533086811625938097806914864046771752530882343006909792656029881699709517440891299902200215847140933602778297469614130190624390747225316031141951905798786253478447868548827871554661181246770893687294592419474234005093485520400594620661950086688739827504404740345739545129594565639343726498382471578379152171566199996163304169542820488843356151195976030806120986953049095276015221458487787455505396628478205958692579722357525433435042355758664395797100266042834927884838341044139525884966038182075129271152821153170447357812886394487706006147590955724769217979540262840218802334376456047613230412970512684459823361972076945624193849487551755513727161860285570751540722684838753091412684516083236266828894276535157315914663064618793898472730040292759439886270710847531425632084160367209424210121485327771683276681467732898222952605494897588616569111599809771549736882314799216791850880289611252642415558217495137177766718954523785290335422626506606880801186021870582606098844683828701780006306979894122541005004404914735653033170339548086718579838222662040729324676733508682526842650205373877572097196870340853139557968869532369609721118030083746922023625068839023465517413869909537988916776485444141233968728481758801458131785079793247529484575355805682097003215385774368839333712568934367349647920785093629552690548670545762125960603373981985505895539523182964821196835024594916981500104214837327778520894853494303486129703468094466398745628123517843706251655493074157331720068950902006798264134561713379997702514191541443853588478466542098535179607742332354440451622919108629084679440044342011924681282600334789485040276018455958947471755544488154397448704443004425732817813248153314024416850342079218925141520918179290910060239128593131204937520363227809560339252588551451455659681854145098459726418651637990503477607222316624182993079616862202199053792405577493787441601338654526178081744166482993095010304011073940818848542737868001823810750663970044415763870389516054145035209271604329736957666431125978056698486577605743989151079610644907858437824372244336522845348573156173438493066245611513312801095336809775537192874728612)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1034939118742665313878901191711006349608941119222064276666487133299898529413646586779575369036,69453588567981377546616492543972027665278840088617302221160281250465827688885758898874485278469373263,2262706983157752740683138079132966108188005137545979839845748637252307194362208215843029566303572237799798737960167389512115847019860,312791155594304672811971039388591139674471969901230255400803328851928346091405805368004590373007772738963483148795225,8478221260739914251335764080901835482426623247210512988961534154646325480127875292992260681088346,8478221260739914251328527075324503220212650060647469994720704780604722944875409193991766110485852,69453588567981377546942615537763452877374220832153784246510277051733763052452433117145774118903332189,69453588567981377546942617347014847210439774325450425007258837259077273453086246233670524242545982814,568963797548952334723118148300995477128850621846877440658543167098001400907491497168499746815993515720031,4697654129345215404044088389617320824866265841209363281442277439635868165136012218694724533382628607556435297,72151925796941501976124067758994205395121235579453343316268673437170594837425416967971227004030675027548279258467,4660951429520617020329927975312681771535635207584858641635403081466920041297681765960656588176789267279887716,4115773534356604869436934553274769031225232847866932456878086748568902004851614700932858706360088405004635306662794739045,69453588567981377546883293801058330379982029296824074196752013562713890364419352117180547980461194598,1075146929833914002445119207609429708748419740952158049067702543477114777486866424412062867711217727815015,568963797548903444864310835731631783980720348661330848908653217819808765279699059911291754707423967952232,592299588153665148554199831665273396943062169234790039960952003008673286324167096866127170810529201352310147086663017,72151925796941501976148513185964124390915393650125736009011941232710940645609112205428299041366545725635560586602,8478221260739914251297769801620841105803264017754537269197179941009091326068606370146449155538283,309095714152547243063815382604281334629834055684470436776108974257648806545316053087365103950618533628316203706596716,173312846941672109755113290370173978771900022894866108115940929184244200997536025601905717544855391064677776162820901100998212973,16876708003264511321536723452804482,1089500885405517821086594612611,131516928048839331867147993270622908266432338549823831896994374786667596719376473944007923426427780529,4660951429520617020328433941354707399991826832601330196614926332353377362515774424960546940545551118945598899,1034939118742665313879895285827759623442442694823876939594470903712676396432742820830735613401,5394877708606197098753512628057428702168537653819316998618636281987069899990389915214970843366272635894873563,568963797715834470048344341889512023000895003767140275578753529368389534014089589104798156865912237571548,38182514110632894630367558519115129354793941638333771411304461828354901318055634764437874677330131342823088307677,4660951429520617020308539858290421063817619828898165455481501688031604164801713228080795248697536793263848926,38182514110632894630367558519115129354793941638333771411304461828720812048719629711445753301486400166547404471775,126542078467867749497728772032174340807483982395634453761651670045683715132177456095635075113982036518031967622396215794530306080627448987104,5245507856019627377411397789170506460871889363654261490692677621400128115878740697140256119531388568488359657823499566561,91599602321549364247349826719112891238179966364301937925883596006012774540897343408366266428019555810,115653140295818035292769830497959755236,2085219568735173489412706836686876892931461935110376951798906833687152091462583309201622796754250865528464249751077140324531654737407]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4565839513157708614590868656002044645465130231719399599964822648896092256413415724093794137539073726949474645500795061638228451390260753101865807404695005163758653363739193759610758525773261208103505513641101443513311534695987711118622320103913741600736999838921056451909919711158516722980740976643153447779887298707320310945683823995109479762512695118086389736717243063048768115392070585031294362218652870239258941483432921663169871466398843321121073046155961182931260454522741597695978371094396618187796349801664701905487547969296810263708694816857336566077117913950986420278874051191443354610679278873067710812750662596220460217290026027904982047593479097048356129259774247378333817027967969654107581389218710967741326456992714081918031917372029910573671959708452892793702026685231978807664411886902402590634660504355952272203929647573180495362005514367999151629305703141103618477351956100777524100662693478309063679965818759316114360247033778284206726357544170238870894230736073929272021079652968368522485366003519472830200312422062200268865737957290217397029041315157293324089511622195564832722311406692838866116218176544698015514247377120080535943542497960448673086973287947838796138058308407666855425291665580375160984898050808338594054241751063401559582544094912076712275198800130190204110458803645092107186210180875279031792361626369621132825015260983331432936619179570635301887732150333448269383008390935425716758407272426234170058133586645069001474264592490534340411805926846343640282477009331225873039659283706745964043726853694143927044176537716194821315253993531972102185554360817741088422539860915882697220335101680508873452284816962299940158853529717909957619725600658512984689816203909428780217491608778855013144195258217614593084932902199896615930984016873198528121095465656221252041595290470050469594630524374660110847989352228215645861208798024987042987513508658795141722687553788908475511994845410422214243994787549190953163438092483769817656925780337760310385089158857811857379568868244228036864846872721781942469717036668703995000235194309674099620435954306922416444494209335342970914269396030717927252743336234889837838952727417498939113133715188191860108961738752334334424889069340568340611634033526701906747370362421213432481705562897541038484591132369632874772862967828272367474034049773257363501326644308008648455187688394688213380562633776530030406463968389809605908651749305043448965880208983176725408344004579742089815065289381077509565904723919954131560558890973741339766604723576764622467944149311791901444006889246792682621245262844847752110601277801127548150481180657899076876445422500347144161592059855374668612851326501375252158049752109402778093527156736554223665746402503264107116972632854867962087592672994561795041544410196837589274788386702220363483747256377888271208490981731375506140390531861983665322682909116441070887089196420911772058249246833632998044343452014705602402746994872772064049384555792909108214240403337)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [126335341643391761948108055628784954786247695217537143147764542639146736614057770097950496]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 289 s23 15872 (Replay.Compact.unpack 289 15872 6583614762415392116754831718393129294782835459154548471827384323225257191231627116860762828959700178936917705230169477888613422159068291717643883993366293360326078291386114538084727529070149392220345377140392398654807104544447057778336214007069677169604414457223128588173080915856595570219288387010973990642240633348437015436512511677140212404881566690709378484213909053061275902572397199798970797621154332304531795236262336898121306670460550232151227633355673432769565188014663165141303141540792165726751882837091752639534565725270371441830415978675086159180034276530064921443865208664258510381038474682791961069504187753037835455337921858235550403109972817897660293928439448548198795419401744819935613935979585932679670532191594127172846986598467611958952414349601960859707736906447854056030400275258761225337758991578766025102575619295053149239790217834657334249777376780370592215062670743575804202319483822558547218245167589805236290765339131920693691143350916890763283331456118024743840264057523711719439717422101860709474281916125609436208340680600342347368142207494262808928674839128802641632287023340417863379949636305669235585582649380170170959602422787418830334174753491629240880784776291046036673047669583323926089663686718108107182848834889743808922679327331782831817034914942156659979591909305153624326118460817671860670960612987651826630132752294709677257792604893587142786887339765386351564096466522564099023838776542570067345762596005736164434905064091714135247949314499307959122700656618506602867302785452468314082880428519486085444084436603150942284654888157136894426408426455714538579301598777378981276417001803102300883933388)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32570059061724203403044916048043613716352054450854153888216437707860552712200 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))) 16160
  rw [show get s24 16160 = 32570059061724203403044916048043613716352054450854153888216437707860552712200 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32570059061724203403044916048043613716352054450854153888216437707860552712200)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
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
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32570059061724203403044916048043613716352054450854153888216437707860552712200 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32570059061724203403044916048043613716352054450854153888216437707860552712200 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=65 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b38,b49,b56,b60,b61,b62,b63,b65,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b38 b49 b56 b60 b61 b62 b63 b65 b76 b77 b86 b112 b113 b120 b125 b127
