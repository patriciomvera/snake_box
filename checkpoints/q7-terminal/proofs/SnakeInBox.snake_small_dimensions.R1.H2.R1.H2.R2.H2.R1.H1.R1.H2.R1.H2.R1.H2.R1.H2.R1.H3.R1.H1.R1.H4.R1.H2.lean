import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 8246941245443)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (.fork (leaf 39034206347267) (leaf 39035280089091)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 13745036271621)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4309263)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44531361898505) (leaf 44532435656719)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4374801) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)))) (.fork (.fork (leaf 64327134912533) (leaf 4276501)) (.fork (leaf 4342037) (.fork (leaf 688339998553290462583100424198) (leaf 4260119)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 84114854322197)) (.fork (leaf 84118612418581) (.fork (leaf 84118612484121) (leaf 35737953378329)))) (.fork (.fork (leaf 85218258313243) (leaf 85218258542619)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 18143888236565) (leaf 51129505521691)))) (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (.fork (leaf 34636831121435) (leaf 52228882915343)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 35736342749201)) (.fork (leaf 53328528793617) (leaf 53330676293663))) (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 35736342732817) (.fork (leaf 53330676293661) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 713101823203087120943374598160) (leaf 70925010083873)))) (.fork (.fork (leaf 4227361) (leaf 4292897)) (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 727958917284696616160911966214) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95111849812011))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4374829) (leaf 61027123585039)))) (.fork (.fork (leaf 96214717030447) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 69826437963823) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 757673105447744466510940487698) (leaf 4276531)))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 66528305684533) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685)))) (.fork (.fork (leaf 4358453) (leaf 65425170161715)) (.fork (leaf 100609542250547) (.fork (leaf 35738356228151) (leaf 66528439902263)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 66524279136309)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 66524279136281) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 70926620696633) (leaf 34638576115739)) (.fork (leaf 34638576050203) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 35738356228129)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)))) (.fork (.fork (leaf 51132995575877) (leaf 4342085)) (.fork (leaf 807196751205625974773244248070) (.fork (leaf 4211015) (leaf 4260167)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 50033081294923) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 53332555735117) (leaf 4342093))))) (.fork (.fork (.fork (leaf 61029271330831) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 4211023) (.fork (leaf 53331750412365) (leaf 62127843434573)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 62128917192783)) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192721) (leaf 836910939368709852820780105746))))) (.fork (.fork (.fork (leaf 4211027) (leaf 64327672045651)) (.fork (leaf 51133264076821) (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 53332555800661) (leaf 66528305946709)) (.fork (leaf 4342101) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391)) (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 53332287348821)))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526963769429) (.fork (leaf 66526426865689) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (.fork (leaf 53332555817037) (leaf 68725987057755)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725718605901) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 70926889394269) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332555800657)) (.fork (leaf 53332555800609) (.fork (leaf 53332555735073) (leaf 53332287299617)))) (.fork (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 55531981545509))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4243813)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 70926621089897)) (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 62129722712109)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792233005) (leaf 69826572574827)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (leaf 69826438324303)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291535) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377399) (leaf 69827109511271)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 66528440295481) (leaf 66528305946681)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 137997233135739)) (.fork (leaf 69827243696219) (leaf 137997233119347))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4358525) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 69826975227999) (leaf 69826975227967)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826975096895) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (leaf 74225961426947) (leaf 107211310260227)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 90719709601923) (.fork (leaf 960700713901814876047806603268) (leaf 4440453)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 91819355463811)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4473223))))) (.fork (.fork (.fork (leaf 4505991) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 88520954880137) (leaf 119310501748873))))) (.fork (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 96216999387271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607)))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998)) (.fork (leaf 114912857825423) (.fork (leaf 131405532487823) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4538767) (.fork (leaf 88520417992841) (leaf 88520417992721)))) (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 101716973527189) (.fork (leaf 119311307055253) (leaf 134704470073493)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 101717107744919)))) (.fork (.fork (leaf 119311441272983) (leaf 88520954929301)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))))) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 1010224360840251973481320841352) (leaf 106115288539289)))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571545) (leaf 1015176725534081272640691126410)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 88521357615247))))) (.fork (.fork (.fork (leaf 122606352326811) (leaf 88521357598865)) (.fork (leaf 106113677910169) (.fork (leaf 88521223381137) (leaf 1030033819615609698666218127392)))) (.fork (.fork (leaf 4571553) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734))))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 4456871)) (.fork (leaf 128104447402149) (.fork (leaf 128105521160359) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 129204361732267)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129205167038635) (leaf 1054795642494563965795006758954)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4555179) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 4440493)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 93, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 96218744414351) (.fork (leaf 96218744414255) (leaf 1064700371882245078263190896686)))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))))) (.fork (.fork (.fork (leaf 4407727) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107974323) (leaf 134702322327605)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4555189) (leaf 105015642841255)))) (.fork (.fork (leaf 100617327796375) (leaf 105015642742935)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 101717107974313) (leaf 101717107974297)))) (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 102816351084699)))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 103916399665325) (.fork (leaf 139100905971885) (leaf 105015911309487)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4587973)))) (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 128106595147973) (leaf 128107132035271)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311039013061) (leaf 128107132035269)) (.fork (leaf 128107668906181) (.fork (leaf 1129066605497276867736515969096) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 129207314784459) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (leaf 4407755) (leaf 121509793849541)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (.fork (leaf 4489679) (leaf 4506063)))) (.fork (.fork (leaf 114912858317001) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 132505178595473)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 133605092925651)))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4522451)) (.fork (leaf 4587987) (.fork (leaf 134704738771141) (leaf 1158785629363652716748094996564))))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4522453) (leaf 4587989)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 4407767) (leaf 119311441764553)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 119311441666201)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 1168690358751333830316596461656) (leaf 4456921)) (.fork (leaf 4473305) (.fork (leaf 138003542139035) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (.fork (leaf 139103053717661) (leaf 1178595087991454503742496538716)))) (.fork (.fork (leaf 4424157) (leaf 4563499)) (.fork (leaf 129207986053219) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 131407277777123) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388457) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 141303956250857)) (.fork (leaf 4456937) (leaf 4473321))) (.fork (.fork (leaf 4506089) (leaf 4588009)) (.fork (leaf 131407411962027) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 139104127639725) (leaf 130307900154029)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507191861423)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 4489711)) (.fork (leaf 4588015) (.fork (leaf 132507192074449) (leaf 141303419314385)))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4530727))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 134706483716275)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344051) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483601589)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4473333)) (.fork (leaf 135805995245751) (.fork (leaf 1242968575382764907675556167798) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4497955) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867)))) (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 141304224768221)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224719069) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (leaf 4432411)) (.fork (leaf 1267728283084202655529647472768) (.fork (leaf 1267728283084220674326203465856) (leaf 4424193))))) (.fork (.fork (.fork (leaf 4456961) (leaf 4489729)) (.fork (leaf 4522497) (.fork (leaf 4555265) (leaf 4588033)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))))) (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 96217535471641) (.fork (leaf 98416558759961) (leaf 99516070404121)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110135758901) (leaf 138000991215671)) (.fork (leaf 138003004481621) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 1138755))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 15033524320) (.fork (leaf 16107044875) (leaf 16107266160)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 0 26 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩,⟨(jointC h 4 1 47 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 9866182672)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 117657408552976) (.fork (leaf 123154966773776) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 13422977096) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 15033589856) (leaf 16107331696)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 47 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 47 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11678277678) (leaf 12080930868))) (.fork (.fork (leaf 12215148598) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 14228414548)) (.fork (leaf 14362632278) (.fork (leaf 15033720928) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 16644333688)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 16 1 42 0 (by decide)),⟨(jointC h 16 1 47 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 123156980039726)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 131953475846196)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 47 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩,⟨(jointC h 25 0 32 1 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 131953610063926))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 16107044931)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 47 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 47 0 (by decide)),⟨(jointC h 32 1 47 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107724912) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (leaf 123158724870216) (leaf 131954818023496)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 123158993305676) (.fork (leaf 131955086458956) (leaf 136353133035596)))) (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 123159127523406) (.fork (leaf 131955220676686) (leaf 136353267253326)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 47 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩,⟨(jointC h 37 0 47 0 (by decide)),⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 47 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138552290541646) (leaf 123159530176596)) (.fork (leaf 131955623329876) (leaf 136353669906516))) (.fork (.fork (leaf 123159664394326) (leaf 131955757547606)) (.fork (leaf 138552827412566) (.fork (leaf 131956428636256) (leaf 136354475212896))))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236427)))) (.fork (.fork (leaf 2236555) (leaf 2465803)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 47 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 47 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),⟨(jointC h 47 0 55 0 (by decide)),(jointC h 47 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 47 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2891787) (leaf 2891915)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3088395)))) (.fork (.fork (leaf 3088523) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481739))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3743883)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 4071563)))) (.fork (.fork (leaf 21543125008) (leaf 24764350480)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 25703874576)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27448705040) (leaf 28522446864)) (.fork (leaf 30938365968) (.fork (leaf 2629779) (leaf 3088531)))) (.fork (.fork (leaf 3121299) (leaf 3350675)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 2236451))))) (.fork (.fork (.fork (leaf 2236579) (leaf 2531363)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2891811)))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3088419) (.fork (leaf 3285027) (leaf 3285155)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3350691) (leaf 3481763)) (.fork (leaf 3514531) (.fork (leaf 3580067) (leaf 3596451)))) (.fork (.fork (leaf 3743907) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 3842211) (leaf 4071587))))) (.fork (.fork (.fork (leaf 4169891) (leaf 18322145326)) (.fork (leaf 21543370798) (.fork (leaf 23690854446) (leaf 24764596270)))) (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 28791128110)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 1 21 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 1 41 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29327999022) (leaf 30670176302)) (.fork (leaf 30938611758) (leaf 31072829486))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 23690903604))))) (.fork (.fork (.fork (leaf 24764645428) (leaf 26912129076)) (.fork (leaf 27448999988) (.fork (leaf 28522741812) (leaf 28925394996)))) (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 33354580020) (leaf 18322210870)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 11 1 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 38 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 25301532726)))) (.fork (.fork (leaf 25569968182) (leaf 26106839094)) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 28791193654))))) (.fork (.fork (.fork (leaf 28925411382) (leaf 29328064566)) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 31072895030)))) (.fork (.fork (leaf 33354596406) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2482371) (leaf 2629699)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 1 1 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 25 1 (by decide))⟩,⟨(endpointC h 26 0 35 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 1 22 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2728003)) (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 3022915)))) (.fork (.fork (leaf 3023043) (leaf 3088451)) (.fork (leaf 3088579) (.fork (leaf 3285059) (leaf 3285187))))) (.fork (.fork (.fork (leaf 3350723) (leaf 3481667)) (.fork (leaf 3481795) (.fork (leaf 3530819) (leaf 3580099)))) (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 4071619) (leaf 4169923)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 1 59 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 0 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322358344) (leaf 20335624264)) (.fork (leaf 21543583816) (.fork (leaf 23691067464) (leaf 24764809288)))) (.fork (.fork (leaf 25301680200) (leaf 25570115656)) (.fork (leaf 25704333384) (.fork (leaf 26912292936) (leaf 27449163848))))) (.fork (.fork (.fork (leaf 28522905672) (leaf 28791341128)) (.fork (leaf 28925558856) (.fork (leaf 29328212040) (leaf 30938824776)))) (.fork (.fork (leaf 31475695688) (leaf 33354743880)) (.fork (leaf 20335657036) (.fork (leaf 21543616588) (leaf 24764842060)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩,⟨(endpointC h 35 0 62 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 21 1 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 41 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 22 0 (by decide)),⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301712972) (leaf 26912325708)) (.fork (leaf 27449196620) (leaf 28522938444))) (.fork (.fork (leaf 28925591628) (leaf 33354776652)) (.fork (leaf 34160083020) (.fork (leaf 18322407502) (leaf 20335673422))))) (.fork (.fork (.fork (leaf 21543632974) (leaf 24764858446)) (.fork (leaf 28522954830) (.fork (leaf 30938873934) (leaf 18322456660)))) (.fork (.fork (leaf 21543682132) (leaf 24764907604)) (.fork (leaf 25704431700) (.fork (leaf 26912391252) (leaf 28523003988)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩,⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 61 1 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 62 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938923092) (leaf 21543698518)) (.fork (leaf 24764923990) (.fork (leaf 25301794902) (leaf 25570230358)))) (.fork (.fork (leaf 27449278550) (leaf 29328326742)) (.fork (leaf 30938939478) (.fork (leaf 18322554976) (leaf 20335820896))))) (.fork (.fork (.fork (leaf 21543780448) (leaf 24765005920)) (.fork (leaf 25301876832) (.fork (leaf 26912489568) (leaf 27449360480)))) (.fork (.fork (leaf 28523102304) (leaf 29328408672)) (.fork (leaf 30939021408) (.fork (leaf 33354940512) (leaf 18322686064)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),⟨(endpointC h 42 0 59 0 (by decide)),(endpointC h 42 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 11 1 (by decide)),(endpointC h 42 0 25 1 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),⟨(endpointC h 47 0 7 0 (by decide)),(endpointC h 47 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 31 0 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩,⟨(endpointC h 47 0 59 0 (by decide)),⟨(endpointC h 47 0 7 1 (by decide)),(endpointC h 47 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 19 1 (by decide)),(endpointC h 47 0 25 1 (by decide))⟩,⟨(endpointC h 47 0 37 1 (by decide)),⟨(endpointC h 47 0 55 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335951984) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 22349217904) (leaf 23020306544)))) (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (.fork (leaf 25704661104) (leaf 26912620656))))) (.fork (.fork (.fork (leaf 27449491568) (leaf 28523233392)) (.fork (leaf 28925886576) (.fork (leaf 29328539760) (leaf 30670717040)))) (.fork (.fork (leaf 30939152496) (leaf 31073370224)) (.fork (leaf 31476023408) (.fork (leaf 33355071600) (leaf 34160377968)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 61 0 (by decide)),⟨(endpointC h 55 0 62 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩,⟨(endpointC h 55 0 22 1 (by decide)),⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 38 1 (by decide))⟩,⟨(endpointC h 55 0 41 1 (by decide)),⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322751608) (leaf 21543977080)) (.fork (leaf 23691460728) (.fork (leaf 24765202552) (leaf 26912686200)))) (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 30939218040) (.fork (leaf 33355137144) (leaf 18322784380))))) (.fork (.fork (.fork (leaf 20336050300) (leaf 21544009852)) (.fork (leaf 23691493500) (.fork (leaf 24765235324) (leaf 25302106236)))) (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (.fork (leaf 30670815356) (leaf 30939250812)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 47 0 (by decide)),⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩,⟨(endpointC h 59 0 37 1 (by decide)),⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 47 0 (by decide)),⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 8246941245443)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (.fork (leaf 39034206347267) (leaf 39035280089091)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 13745036271621)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4309263))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44531361898505) (leaf 44532435656719)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4374801) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)))) (.fork (.fork (leaf 64327134912533) (leaf 4276501)) (.fork (leaf 4342037) (.fork (leaf 688339998553290462583100424198) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 84114854322197)) (.fork (leaf 84118612418581) (.fork (leaf 84118612484121) (leaf 35737953378329)))) (.fork (.fork (leaf 85218258313243) (leaf 85218258542619)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 18143888236565) (leaf 51129505521691)))) (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 4243741) (.fork (leaf 34636831121435) (leaf 52228882915343)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 35736342749201)) (.fork (leaf 53328528793617) (leaf 53330676293663))) (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 35736342732817) (.fork (leaf 53330676293661) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 713101823203087120943374598160) (leaf 70925010083873)))) (.fork (.fork (leaf 4227361) (leaf 4292897)) (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 727958917284696616160911966214) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95111849812011))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4374829) (leaf 61027123585039)))) (.fork (.fork (leaf 96214717030447) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))))) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 69826437963823) (.fork (leaf 4210991) (leaf 4358447)))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957)))))) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 757673105447744466510940487698) (leaf 4276531)))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 66528305684533) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685)))) (.fork (.fork (leaf 4358453) (leaf 65425170161715)) (.fork (leaf 100609542250547) (.fork (leaf 35738356228151) (leaf 66528439902263))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 66524279136309)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 66524279136281) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 70926620696633) (leaf 34638576115739)) (.fork (leaf 34638576050203) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 35738356228129)))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)))) (.fork (.fork (leaf 51132995575877) (leaf 4342085)) (.fork (leaf 807196751205625974773244248070) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 50033081294923) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 53332555735117) (leaf 4342093))))) (.fork (.fork (.fork (leaf 61029271330831) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 4211023) (.fork (leaf 53331750412365) (leaf 62127843434573)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 62128917192783)) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192721) (leaf 836910939368709852820780105746))))) (.fork (.fork (.fork (leaf 4211027) (leaf 64327672045651)) (.fork (leaf 51133264076821) (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 53332555800661) (leaf 66528305946709)) (.fork (leaf 4342101) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)))))) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391)) (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 53332287348821)))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526963769429) (.fork (leaf 66526426865689) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 52233044189211) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (.fork (leaf 53332555817037) (leaf 68725987057755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718605901) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 70926889394269) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))))) (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332555800657)) (.fork (leaf 53332555800609) (.fork (leaf 53332555735073) (leaf 53332287299617)))) (.fork (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 55531981545509))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4243813)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 70926621089897)) (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 62129722712109)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792233005) (leaf 69826572574827)))))) (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (leaf 69826438324303)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291535) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 70927023743087)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377399) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 66528440295481) (leaf 66528305946681)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 137997233135739)) (.fork (leaf 69827243696219) (leaf 137997233119347))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4358525) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 69826975227999) (leaf 69826975227967)))))) (.fork (.fork (.fork (.fork (leaf 69826975096895) (leaf 69826438225983)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (leaf 74225961426947) (leaf 107211310260227)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 90719709601923) (.fork (leaf 960700713901814876047806603268) (leaf 4440453)))))) (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 91819355463811)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4473223))))) (.fork (.fork (.fork (leaf 4505991) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 88520954880137) (leaf 119310501748873))))) (.fork (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 96216999387271)))))) (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607)))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998)) (.fork (leaf 114912857825423) (.fork (leaf 131405532487823) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4538767) (.fork (leaf 88520417992841) (leaf 88520417992721)))) (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 101716973527189) (.fork (leaf 119311307055253) (leaf 134704470073493)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 101717107744919)))) (.fork (.fork (leaf 119311441272983) (leaf 88520954929301)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))))) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 1010224360840251973481320841352) (leaf 106115288539289)))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571545) (leaf 1015176725534081272640691126410)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 88521357615247))))) (.fork (.fork (.fork (leaf 122606352326811) (leaf 88521357598865)) (.fork (leaf 106113677910169) (.fork (leaf 88521223381137) (leaf 1030033819615609698666218127392)))) (.fork (.fork (leaf 4571553) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734))))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 4456871)) (.fork (leaf 128104447402149) (.fork (leaf 128105521160359) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 129204361732267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129205167038635) (leaf 1054795642494563965795006758954)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4555179) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421)))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 96218744414351) (.fork (leaf 96218744414255) (leaf 1064700371882245078263190896686)))) (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))))) (.fork (.fork (.fork (leaf 4407727) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101717107974323) (leaf 134702322327605)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4555189) (leaf 105015642841255)))) (.fork (.fork (leaf 100617327796375) (leaf 105015642742935)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))))) (.fork (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 101717107974313) (leaf 101717107974297)))) (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 102816351084699)))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 103916399665325) (.fork (leaf 139100905971885) (leaf 105015911309487))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 4587973)))) (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 128106595147973) (leaf 128107132035271)))))) (.fork (.fork (.fork (.fork (leaf 119311039013061) (leaf 128107132035269)) (.fork (leaf 128107668906181) (.fork (leaf 1129066605497276867736515969096) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 129207314784459) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))) (.fork (.fork (leaf 4407755) (leaf 121509793849541)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)) (.fork (leaf 4407759) (.fork (leaf 4489679) (leaf 4506063)))) (.fork (.fork (leaf 114912858317001) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 132505178595473)))))) (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 133605092925651)))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4522451)) (.fork (leaf 4587987) (.fork (leaf 134704738771141) (leaf 1158785629363652716748094996564))))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4522453) (leaf 4587989)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 4407767) (leaf 119311441764553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 119311441666201)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 1168690358751333830316596461656) (leaf 4456921)) (.fork (leaf 4473305) (.fork (leaf 138003542139035) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (.fork (leaf 139103053717661) (leaf 1178595087991454503742496538716)))) (.fork (.fork (leaf 4424157) (leaf 4563499)) (.fork (leaf 129207986053219) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 131407277777123) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388457) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 141303956250857)) (.fork (leaf 4456937) (leaf 4473321))) (.fork (.fork (leaf 4506089) (leaf 4588009)) (.fork (leaf 131407411962027) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 139104127639725) (leaf 130307900154029)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 4489711)) (.fork (leaf 4588015) (.fork (leaf 132507192074449) (leaf 141303419314385)))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4530727))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 134706483716275)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344051) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483601589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 4473333)) (.fork (leaf 135805995245751) (.fork (leaf 1242968575382764907675556167798) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4497955) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867)))) (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 141304224768221)))))) (.fork (.fork (.fork (.fork (leaf 141304224719069) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (leaf 4432411)) (.fork (leaf 1267728283084202655529647472768) (.fork (leaf 1267728283084220674326203465856) (leaf 4424193))))) (.fork (.fork (.fork (leaf 4456961) (leaf 4489729)) (.fork (leaf 4522497) (.fork (leaf 4555265) (leaf 4588033)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))))) (.fork (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 96217535471641) (.fork (leaf 98416558759961) (leaf 99516070404121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110135758901) (leaf 138000991215671)) (.fork (leaf 138003004481621) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 1138755))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 15033524320) (.fork (leaf 16107044875) (leaf 16107266160)))))) (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 9866182672)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 117657408552976) (.fork (leaf 123154966773776) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 13422977096) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 15033589856) (leaf 16107331696)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11678277678) (leaf 12080930868))) (.fork (.fork (leaf 12215148598) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 14228414548)) (.fork (leaf 14362632278) (.fork (leaf 15033720928) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 16644333688)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (leaf 123156980039726)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 131953475846196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 131953610063926))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 16107044931)))))) (.fork (.fork (.fork (.fork (leaf 16107724912) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (leaf 123158724870216) (leaf 131954818023496)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 123158993305676) (.fork (leaf 131955086458956) (leaf 136353133035596)))) (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 123159127523406) (.fork (leaf 131955220676686) (leaf 136353267253326)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138552290541646) (leaf 123159530176596)) (.fork (leaf 131955623329876) (leaf 136353669906516))) (.fork (.fork (leaf 123159664394326) (leaf 131955757547606)) (.fork (leaf 138552827412566) (.fork (leaf 131956428636256) (leaf 136354475212896))))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236427)))) (.fork (.fork (leaf 2236555) (leaf 2465803)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))))) (.fork (.fork (.fork (.fork (leaf 2891787) (leaf 2891915)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3088395)))) (.fork (.fork (leaf 3088523) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481739))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3743883)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 4071563)))) (.fork (.fork (leaf 21543125008) (leaf 24764350480)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 25703874576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 27448705040) (leaf 28522446864)) (.fork (leaf 30938365968) (.fork (leaf 2629779) (leaf 3088531)))) (.fork (.fork (leaf 3121299) (leaf 3350675)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 2236451))))) (.fork (.fork (.fork (leaf 2236579) (leaf 2531363)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2891811)))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3088419) (.fork (leaf 3285027) (leaf 3285155)))))) (.fork (.fork (.fork (.fork (leaf 3350691) (leaf 3481763)) (.fork (leaf 3514531) (.fork (leaf 3580067) (leaf 3596451)))) (.fork (.fork (leaf 3743907) (leaf 3776547)) (.fork (leaf 3776675) (.fork (leaf 3842211) (leaf 4071587))))) (.fork (.fork (.fork (leaf 4169891) (leaf 18322145326)) (.fork (leaf 21543370798) (.fork (leaf 23690854446) (leaf 24764596270)))) (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 28791128110))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29327999022) (leaf 30670176302)) (.fork (leaf 30938611758) (leaf 31072829486))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 23690903604))))) (.fork (.fork (.fork (leaf 24764645428) (leaf 26912129076)) (.fork (leaf 27448999988) (.fork (leaf 28522741812) (leaf 28925394996)))) (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 33354580020) (leaf 18322210870)))))) (.fork (.fork (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 25301532726)))) (.fork (.fork (leaf 25569968182) (leaf 26106839094)) (.fork (leaf 26912145462) (.fork (leaf 28522758198) (leaf 28791193654))))) (.fork (.fork (.fork (leaf 28925411382) (leaf 29328064566)) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 31072895030)))) (.fork (.fork (leaf 33354596406) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2482371) (leaf 2629699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 2728003)) (.fork (leaf 2744387) (.fork (leaf 2891843) (leaf 3022915)))) (.fork (.fork (leaf 3023043) (leaf 3088451)) (.fork (leaf 3088579) (.fork (leaf 3285059) (leaf 3285187))))) (.fork (.fork (.fork (leaf 3350723) (leaf 3481667)) (.fork (leaf 3481795) (.fork (leaf 3530819) (leaf 3580099)))) (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 4071619) (leaf 4169923)))))) (.fork (.fork (.fork (.fork (leaf 18322358344) (leaf 20335624264)) (.fork (leaf 21543583816) (.fork (leaf 23691067464) (leaf 24764809288)))) (.fork (.fork (leaf 25301680200) (leaf 25570115656)) (.fork (leaf 25704333384) (.fork (leaf 26912292936) (leaf 27449163848))))) (.fork (.fork (.fork (leaf 28522905672) (leaf 28791341128)) (.fork (leaf 28925558856) (.fork (leaf 29328212040) (leaf 30938824776)))) (.fork (.fork (leaf 31475695688) (leaf 33354743880)) (.fork (leaf 20335657036) (.fork (leaf 21543616588) (leaf 24764842060)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25301712972) (leaf 26912325708)) (.fork (leaf 27449196620) (leaf 28522938444))) (.fork (.fork (leaf 28925591628) (leaf 33354776652)) (.fork (leaf 34160083020) (.fork (leaf 18322407502) (leaf 20335673422))))) (.fork (.fork (.fork (leaf 21543632974) (leaf 24764858446)) (.fork (leaf 28522954830) (.fork (leaf 30938873934) (leaf 18322456660)))) (.fork (.fork (leaf 21543682132) (leaf 24764907604)) (.fork (leaf 25704431700) (.fork (leaf 26912391252) (leaf 28523003988)))))) (.fork (.fork (.fork (.fork (leaf 30938923092) (leaf 21543698518)) (.fork (leaf 24764923990) (.fork (leaf 25301794902) (leaf 25570230358)))) (.fork (.fork (leaf 27449278550) (leaf 29328326742)) (.fork (leaf 30938939478) (.fork (leaf 18322554976) (leaf 20335820896))))) (.fork (.fork (.fork (leaf 21543780448) (leaf 24765005920)) (.fork (leaf 25301876832) (.fork (leaf 26912489568) (leaf 27449360480)))) (.fork (.fork (leaf 28523102304) (leaf 29328408672)) (.fork (leaf 30939021408) (.fork (leaf 33354940512) (leaf 18322686064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20335951984) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 22349217904) (leaf 23020306544)))) (.fork (.fork (leaf 23691395184) (leaf 25302007920)) (.fork (leaf 25570443376) (.fork (leaf 25704661104) (leaf 26912620656))))) (.fork (.fork (.fork (leaf 27449491568) (leaf 28523233392)) (.fork (leaf 28925886576) (.fork (leaf 29328539760) (leaf 30670717040)))) (.fork (.fork (leaf 30939152496) (leaf 31073370224)) (.fork (leaf 31476023408) (.fork (leaf 33355071600) (leaf 34160377968)))))) (.fork (.fork (.fork (.fork (leaf 18322751608) (leaf 21543977080)) (.fork (leaf 23691460728) (.fork (leaf 24765202552) (leaf 26912686200)))) (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 30939218040) (.fork (leaf 33355137144) (leaf 18322784380))))) (.fork (.fork (.fork (leaf 20336050300) (leaf 21544009852)) (.fork (leaf 23691493500) (.fork (leaf 24765235324) (leaf 25302106236)))) (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28523331708) (.fork (leaf 30670815356) (leaf 30939250812))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,37193103907136902041603,35421460036242077421576,43893531317140859200334999466348554,513829190448619188720341005,29856974738307892275596510602104847,29856945013238511299420266272559124,249914984625692740376979467474434691093,244597423605448176702958263867608043547,249914984625695158228834904699001540641,3644649027684030516660369002530,43974660955555465882030788471492644,252573765106094788093570493781053444134,180786690887054981592196098807461842984,2795589178279578608743152335584827031729545696354209435692,42512821916204311943080085215842350,65041907921175605201674990179909239969990794612786,4536095224758256227553485590581,13470597561010530488816491844017154292746227775,22068687851214777970012097658523715,204715716399240931661029344854877540421,244597423595527730689204753130610757707,3169205089899514502266808701004,281811994949073091083036218040371122253,34400878286054996355003299541553232,139864739921,140940972115,145237708884,3644650234838908657026756776023,36602663981582066421849,3644650234838908665822849798234,337644682622678749505226878858565652573,271179793743935201530920368754601496670,233962301564954217193286210091148644447,42269670743487100654289191162679393,29856974738307892383682901658996834,146314006629,139865002086,149533528167,29856826167367962444069992996016234,140938743916,146311647343,125909635185,281811264772426257750606996552715341939,139864215668,3644632100508856551023087980663,16227651028448488187694398508830841,142011240570,1287211731688800043706501192404475069912759643485245564,3288099320137791868688260272253,3288099321908733349556975439998,3723878398533872701730916634753,3268289863133344097525284802690,1045470398483157349914559864279439204421764,233962301564917945434128989302559871109,34388352219162156208263,249914984615784383621548223609961156745,249914984615784381850534671952799076491,212692057929625910616795628322530791571,2206991148294064896001969964121238533673771585601999573144,212692057483959033993285395959386706082,3169281252668872079474821173411,25962752021863400093065534578921644,212692057335377215059369014069516308654,265862232723678548598829126245079847090,3169205088866370713557492830475,26936109646286007343011323707789606,43162096766047774152942870219264315,24989711368122979023220606944547153,24990355211791360284353322327609683,751328401830199965595201289394025873053751355124289877,34887626399937359663897861271523670,220668398865760987745790957904384790872,43242750948432238402841872903016794,253903155380969617994779996593158066524,29858083935000943687662457752916334,285803329997958015855437189731939979632,271179793743935201531046476141237637490,30830530399284353119650688324735347,5527172514327348139402941325684415646739128916964385533389171733205364,5203653154320951944666763237156511947961634061788406631191456769282421,51462683298664730293594012856467653416999391298242573696473780503860121974,3723878398533908730527130325369,265862476172014914599720371986606068092,22068687928586473165191941049422205,29856945013238511299349896722157950,212690516010896621932307325074059301249,25962722349988821341376621411570052,986041800329973693180084281238974473071827021942674206068242051941085310470473424887038251399,244597423605431250413191978365706736010,1644360053834124907879560590187592115753355,265862395022569459364472591800288678284,265862475835286759219624245176182509966,265862232723678548598829143839681810832,32454242362093741088905258800255379,25962752089563983969351706162401686,25962752089568706389893164498194840,14693167810588683086336914914838644043607714476308477446515068508534301347533295096218,271179956122054274810828167504234025372,212692057414605377573507233281307840925,25962682735907564155164629111148958,2221506200552036980309000792616955120718241,1726894294938931088029083721610146344229195524180312869424504170301743444599935395,180786691213871151963536491380830638500,25962603507745050016945417319125414,289791500822561956476607493682885169575,311059879228909325849004238567654429096,311059148824479106845913790120268009897,244597424051106590845695162835050860971,34887794776707811614253449079099821,244597423595537402833829644264231375278,244597423605431251003163465779297948080,25962752089563983807211123655053746,42594189297145527381072347183255988,35374632025900666463176820036080054,244591987919657472650655796081387278775,2504646385162247045344412018594736892187066,4575714140242945341170752360891,1916619174338915858696245878534242788872637,244588337076025290608459886472533021119,212692057454238801643915383324452229569,7508728594362331647110793027096690370557609909915625578325815445590466,14693167810588683086336914915427245066016893736853462477484447854424546730482574201285,44542568424457712653901311507501511,200727545010123037155373195676716569032,212692057454248473050364196373801210314,23447356888771741744569669006987725,41945152189828673927506035142103502,10544766670265815057580245487241964792448763014180277588432,69180182231460557252107028363249246465993554241108548392011860279508612159862676389949762841167172049,2733473160643470340087429075410,4555904682500627811459051950547,30830976061325863755319075577106902,30830976061325863755319076650914265,999813279286761791826310117152228161210990778504024540,34400779250852148744550678072136158,7400888807693729087932124966748611847863061332225463288401401004593634,30830530399284353119650679734309348,2911758290802529200292499755493,3941850149484205748954369036774,4476666848432088471460024291815,904031575804392245143645056591249485087655456158093802,253903155380969617994779963607809233387,24502874109260193320881697697501677,233962301564917944991317048545599984111,265862475864968302991017218532130722289,148460835314,249905249059177049409469909313231000052,14146762533729744731634246133065182297735104927840684911981224410228042705544984859128,22392612138036380899976930207601145,244597423595537402833757533893366813178,1481023850745307100354381416260042962178555,1101580559825538042718301262144090851154053824177017342,121613947391]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 141713432476843820038518486141119383039234627881054629295805638394689134614808217792322355794940684750055422540090552284980090321998806499606770638068494500604745030361586978781742648460056302939273538942188523892882099391001127004249222561502415102882982750587647363402719397854392712131567453115697251391125470751927678902962200393138103772450603273762509319606750105622703748980319672307049472592803288351673894561212707475838732477641737966988102659122508164031162857143447039082254917904222512576963843820977042610854039605343907448684667725850569910641477807679991553097446088229536761484197313376492284843188971207094417118298777412092775925326123149930549421308724666099632099230555596329936072870482120551692276960399637065643228561103477473593595771639369319070161225158141963362152130557992465702439705420249927478940138740421710640871354085195735591531806194059312124586938377138464627884371901221259355513374901629547692172043468929135731769786333986054960147426102370938603394070594931096373577991317114566575358962245456798307660667260742667182347076506107795005500146774861551004192602021364872332276499497512157108841594326282693820029082386074256559481588281480478623379400610317527881839036446300979848696017765098418305168832927124115691631752519175848645649147693026342998311829809848495704133298420735506562465879734603733450038630026426167974104350396036605855420232147271544561517289454346988672546218181127635386770408962529613745067623414031072264839844245822907749756417673454556197392980458513381271922779317108892728306595616445304752752604429361113193384768620917350581500697490878525181359909680656066937099364778791447973345805198872468685693125007050510809309250630143027425080415786593179214369084830860821586398044240990325205278411896215491336531635442129770840126142443186681098873624065937301075522848084851384028777076405394844701220918929334303905211840550400121997921969037397268877429765689584228363725433493000783088269484223878253468103694471266293560344689736946757586615162255236019157661861266932441353786338848808242072301351265101156694729218907955391290579638501631001196322593210884697298758285886130909737365653802338676095721422209089077144846429502834762783348588821187507005932180301228214436629783721046019191678930241318121337711326001443286213840224163874845810988324585344586289314402042709838833270850307204321948489988375128578621368620621659279892424455830912305985492100062486474317257937914757589526775579070080953855029450952138240393112233941564644424403188108717106994244388038873037924097960300414819215934385447300932189612668081417597164346810650646334425699322443764100703421806063143552634877583179224389038054970519820414768307932048476898040003998006969396308192318779428644466687382353037967942147232517203617779827497992709334163444451113349559488407740251515436963431179105542434498638060756985978156740164188983937511193401635227264521599263518705070589966709782549711076956848883005272308412056195965565910214483857414416327847811505681397773712871455680240873111255330802648542252667856638281254385327951835465068999423174125033862343681546959604944284423063857697748577700390768968513112201915208189638504562291228908662486903718214724441326397317495451571129061451961498120009633204508866416391468042684753945427377291165640543117043961579391475736101373575069682683814944945507722609255165168328540155727677077741519050060746770126885030016913140237252711125689861263485526980273319809160095348104122132080882954286359919818295539201785062712687917389422908828450182001159355018275711092704562721340200851290723452558)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [265862475865002157194043504385235358212,25962752089563983933327306921513479,30506011845625926320801136804270605,7346968914360016325542964844058240717209636165485874175863665425027599,253903155380969617994779963608614539792,42837340469862738669863241236419095,7387408834360742285234965366688770163220091882119685034585320840401437,7441328727695043564824299396862809424567366170964766179547528060899870,44461359499843887198057040104985120,45110396607160740651623352146137634,45110475893359959425771834543510053,45434994447018386152554990564086310,138791064103,138792374824,138790015529,138790801962,138791850539,138791981612,138792112685,138792243758,138793685551,41944676733798531495709248820711984,41944914447302065171209562179834417,139867361842,42269433000960491897992718200410676,145239020085,145236660791,145237971512,145238626873,145238757946,145240068667,7293049021025126528753456906400533325168512754535300998476986563596860,7346968914359427808342790936574572586515787043380382143439193784095296,44218049870799285927118155486925377,140937695810,142011306563,142014452292,143087669829,143085048390,143085179463,143085572680,143086752329,143087014474,143087276619,43242988661935772078342186262139468,144158790221,144160363087,147384472144,147385389649,147386438226,147384996435,147386045012,147386569301,147387486806,147387093593,148457951834,148458738267,148459786844,148459983453,7454808701028030367521458996922651109210335621070544433363608225092192,44867086978116139380684467528077921,149531955811,149531693668,149531628134,149533659751,150605697640,150605435497,150605959786,7562648487696632926700127057270729631904884198760706723288022666089068,42270086674409139736314939791774318,8762595218031459531729805416698479,42269611266746657269405941041074800,43567685481380364176538565123379825,42270799756893072633023721590887026,44217594224227918884573400583508595,44542112777886345611356556604084852,44866631331544772338139712624661109,45191149885203199064922868645237366,45515668438861625791706024665813623,130279110805469487187167224528493482616,43893095480028267547037878207058553,44542132587345121000604190248211066,44866651141003547727387346268787323,43812342201985809133755960339599996,44461379309302662587322272380752509,45110416416619516040888584421905023,44217990394058842542234905365320320,156864157617871972998593020418441286273,156865131292377609901809105535169204866,156864157677295512735930502871948923523,25963197756440607443559670334100100,51462683298665333042492155619243780146818488266373651898974735213343969926,3644646608061341711345616720519,29857420399139886651724736125899400,32291636424574613711617968346075785,3169281252668908119266956415626,3169281252668872081673844429451,2852329912262680086762054226572,30830500677841897104213320446415501,3723878398533908730527935632014,3723878398533872701730916668047,3723878398533908756916214698640,5070913132336810622118589895313,5070913132336882697304813867666,4952064843050818288247934423699,3763492480381300689683561190036,3723878398533908756920510714517,3644650234838872628229737812630,2674044787859293618926168248983,29856974740725743914825768683082392,3941811461496542637806823084697,3307908780684086572792720855707,4674761435005335321266385851036,3723878398533908756920509665949,2753243933792595895187973280414,216680227991626146631373964474400739999,3347527697054273456135469601440,4714380351965818014969986159265,5031297842006212819711761978018,4575714142308998702820923478691,3288099321908733349558586053285,3288099321908679299764377227942,4555904681762703998716461060776,4555904683533645479585176228521,4575714142308998702819847901866,4912455596463820795851050586796,4120135278462438794664872514221,4971874301531059630702224675502,4833217762395335503453115126447,4892646137836059539611007259313,3169281252668908119269104423602,3644650234838908665829293298355,3644650234838908665829292249780,3307908780684086572792722690742,4555904683533591429792578015927,4555904683533645479586786841272,28559851264043388645279596993843899,29856826167367962444069992995918524,28559851265248772635984480359682749,25962603507745050016945417319617214,3644649025913053013600563106495,26936159182022499016046890506031808,29856974723799454148540266781774529,3169272794910591342927906902722,29856974740725743464459209144701635,305742966938750860027394045238614332100,25962722379003041012127721604518597,25962722369331634563314672255537862,29856964829951874714095794441851591,41216391921713714539212265485669064,30506011848043778176238358955201225,29858083935000943687647064321692362,30506001937269170889557269914817227,233962301555043439782256570371100021454,28559851265248772581947881634042576,1726897914435975670086581746032614939530776494879315786267314391570977085617246929,1793599586253501353312611684012114876222651011202685527644029778712317041566978770,1726894293613795769699240786568200712767764060542226653374569362656710733609767635,1287202962678927056298359362745851655836206944544625364,30506011848043777960030392737829589,30506011848043777960030395153748694,35374939035030261663501614721929944,22392701337419202919728546404504281,281815240302981611722361493741374804698,110351135219786967002090143837739316239421160329947,2341300877963929563555027906908830953804508,265862394982955378107340423002442961629,1644360053833649480873969609304776561332959,28559851377683448706738262461387488,285803330275256584802972368094839116515,30830976061325863755319075576910566,29856974740727514964384231824331497,252563705030931376126233574522846286571,7293049021025298231111758118166018804026683630127295822235930994316013,59744657580237836572600151464517759449759143853820738513241527989935969006,29856974740725743986936152702030576,265862395022569459364706811967606887155,29856974723800339718400574065513205,30506011840787713996911619969028854,30506011840787714159041206554366711,37321812696675042520708286523020025,1022708447903994442732916303605660711439295861819356968705197455413888507316411005963546825468,303081428020921273522829946884962128637,30830530399283615249872336041448191,37321812696675042628810070742700801,244591987919657472651178308204752179970,212690516020836410021178806148493480708,30506011840787713996916018015605509,2874788520043643710325391624171279861748486,30506011845625926573037897893188359,495762823700328524147462414557684309504144913081274441346499756003386056938248,25962752094399687247816819930993417,25962752094399687247816819124769546,2341268975356205881830385713793776831861515,25962752094407951443202838046872332,233962301564954213651421258353375974158,60628081112628435274059171254387485300500902163820293562076767978580775695,60517922814983518188692954553017136182441371516435496157992399224148759313,30506011840787713978897221459546898,285799435537612702230394078295844393747,8444846459822751663910553098505101549990782121553466645009454353784445022312054388078806528594710,233962301564954217193286221088143971096,1677031144686099795064038543006562897466138,25962752094399687139712835882324763,350926170773647339050603343604129010460,1726899723355681729935821061165183385953992300761802357419583057889165369329226526,1726897914104530072595992646500947235895210257933531453683927028597503982298370848,25962752021863695313050305719440161,372204367015233805325378681560091398947,233962301564917945138891016528707687204,233962301564917945138872997732151694117,25962752096817538851017283140588326,212686865177187307444816908431369081639,7562648487696632926700127057270729632472831287788839725400488347603753,495762823457674194000273756403529941964928988804838397876717913966392011821866,200727544564406592507241439458740343596,28559851265248772599960081387229998,3644777174263631538332431291183,26286993318060046824709804441834290,265862475865002155865607695309296112435,174443973988401363246565036099699655027577094983116954663274222388,233962301564917944991317059540984763191,32453885830526723783090145503744825,34238985495089327422093531833013051,37159860451945310204367207345001277,25962752021863400093087530986476350,32453905642403350847595833979310911,265862476172013705378482625205320028992,253903155390880393044860577660962050884,29856974740725743986881163159966535,269408099156990343750078204944663368059641247310123848,7405832655303098032860191660972618321080153553078332101449,4575714142308980684023291908939,47489730822237565450709589855320293242477733425583309436134607643176473427,21906101777553431281220981841138516,37321971167507623768772758745551701,986041800329973693180084281220875329330904412319797723829273334090100843978027062574020203350,16414829489969283978913743081716961676645405528,30506011845625926573037906215736155,30506011845625926320820933382345564,29856905399157254167244872430818141,212690516020829156466243086382749717342,41216391921714895419063365491626847,30506011840789780032247875438809952,233962301564946960096377471987784618849,233962301564946960096413500785340453731,45191318289781158529746954191278949,4555925234239507208155616023399,25962752021863252519134941309997930,212690516020836418285482280756957942635,134470283546630348015702813886870229444198434116463,1677031148742631301095789977472634523882353,40242836246231619437187652528804723,4912455596463820727671933408118,200727545010072261828227523482348884856,204715715527663444600999124053932512122,3723877189607836898926196953979,14146718064141159144235565316186513741054528640709541098524803629806278332631150400382,44867176101329992963947236874851199,99064255360,5358087406120805716087221326722,20446392229639536091701734535631748,2703965711783543760327469994887,19148842992262549350840910433325960,903428809532925914054214473480055157209849980661241336828087669642,446096283949101959950209933,353583896776798888393265819896591225743,52093929536524157817749,244591987919657471765212080543328801686,7293325467599297389019518627859922320510189930406342802678319198671767,7293049021025126528753456906400533325736459843563434000589452245111705,2337505251030925999026462626716,28559851247114885305742838762869663,265862476172049973448723401007897777056,7562648487697221443900300964770730651434601969662776657236517486760866,4282233123276535247531950838859133605558686627,289791500574969112473386983034631885734,29938074632308680851132003371258794,159521477319078196647846131822777865133,289791500535351403996074101564446774191,9024387452232821558911250618473614195940164889310489744308,180791640716103037802978328794078909370,3971604240612295381216374363068,615378959296248039395660735,337644682622696886934710375181049500608,3644641772358171363418626855874,285803329829580036330057194135986017220,121319087369427989526499044688662689905019254313926,7562648487696804629058428269036215110763055074352701547046967096808392,35537218114064400044272287634527178,29856945013239396436858044321010635,30506001942105612253966901412795340,25962752096817538851017280993006542,212686865177196978851373818865549480911,200727545634048443732645679314963469265,265862394982954168886535065768265520082,25962752096817538850997489246409684,281811264772427466086040704641112740822,14151900158257682655062763612954926895149306335936891609987436176053956625532673820884168961430490,29856945013238510993142506262533083,10794834846150292915268020629002363708123714524,354244615769565360657607717522465985502,29856974738307892383735682780533728,2236781391929624929589575020669613477335854344071460023543765617353888990411157011606980989922,33103021951285464729818228757009384,41965017434389698994899431035885241410077246356048445281603365106438444011,291120891097433160043116065561255810028,30830530399283615249872344632398829,29856964829951874786206165037913070,3763488853013491957046961411055,37322139546697403061859105378800625,244591987919657472651088141645614846962,16415090826825700055800632573809323406120719347,8444846463801337555188846235748199031493035018150141524454784677050002876744990839129014237828084,271175493397689143943090824959410082806,3723878398533908730527935534072,27098388727737259745465289083917306,3644650234838872628229469377532,25962742186043669632272908510729213,252563705030939839788697532302248219646,25962752089563983933305310782460927]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 19471174309122107466987930972178023450195740071821173676796934547851870740512437908074284238022060113676226974122556322571915680907911903085249569735545781895894143963800079536053350921575804165147587849922447831118195980312484107973660674197780421252609997959980318190646110389575835186593571355232586889793274705632318389559740859200000484704169055823653855010846616527415235043302749482606999192749825942783238274405451235327248405980849591195109552785652368692474123235788438340838473675520243573591659316890583390772784441062735386425941455426716486570477815837438526922745133306894167938700543900549095858577861738043360270559071061184239806956564238660305199048622655596944356646189536225319715753444409564937392336289019426798957455469205735296972634833765703268403780354984308156351429850992396545435740299245970666600104607167976242630439706198487717497411605025964851558542706003399409911302309076955007314258414417352093262094028744421747851227043211721065703616250168470501531968294705594275698495840887399207867189606489589426563944091050227904972329710419706278425590969719422294923769696969426286409243690373672358061467910160794742529982056355116654224399964042426304006446531586572111747713201445327064434036492494586803923685253775757448474082034562502421623288016208468224772228532368505025308590301109980154463864199094095500657229940889890463748069334280953805171641794057690742229708939587392415983479261324404588725635059711146133570259048967833173379460850287130533974905499682249739575852768793796156536823023588126200350899770942378996285101657952505113583703419434736383740825165228184351155227197769674879928531071837714588672855771567536129321271566453407353151293534656629637201672860520916337950949158735840441464691989677985075076307781286796730175585051953592510418482688149498915116647186660816010076387813561004984115405842981814683737533230848646240972756803383837322066476828077596076904778261333759612827392407283858865109644568221901743896449530867400299127510322962493525018209661198866753239201742916352282724166256776177337464025348018645127513842317112657130554293935283057413148628882462584168015556674562427405408978834731932193875302627560443662483737692206284540318801909988853081188620836733208883501715876755325653038449065726606432950028348088866570670863385815728965401349299927249350702437796760599981981604278301329540479549806984477246129851624588378623786704621147092635609571524286847725059606779068587008148897989286340664677946152670920391200019015177443350519693382899218047525751810255570504732956997583794056126889101833646201879842397992454931346825879757785226056332526052310701876458628638109727868483285267564895490805579833587988005958353940574229660426214018963702524899377506958316102690071189970242118735483054641351201690962970623487379179474518355278044741140478797144377963154499934392557774942180893511787419842722407872411920175353335785262482371447330357755522316406041299423541976035975469039158357762694490620801438961805544462793910181005724355259618165108790428188431513053276423385102324375218295950667165149967046345932227442650095541036866905344964968507990262707218404081686042082488465053761782627962098971066941197582289731537058395899157273254386458764259523857536258526442061732617739305793354506286001536983017581124603344623366131572132382516348966421083559218366084423142153105079258618019341066165795560454627409479308866672756573731825457795189484772933524028284319065761212904778301058398275193286817980143169404850140449315112017147921841365514454412386913791195599796551030932435901136336712443709679453567525948658219613886585552256687173415398029839721020104760986805457448810152397153091752081248378772715006897469618699393241157058711448392479299510700316120283400182884158663592962513494961180544095799583341348871518049392557203573461606548448830467834397169574085485495008498831340703451558823134599882870279845875227957722570503387841848223353718827433913875353312008717757449725175346135262365439423541600684631345168299696204609744782255458920921286152895146836599980307143176689069313296706727376923273762526561400405284734795245305611714190692140700762825241461402637786388813456393141028124518597526389676750842759334652874995372707036212762281604107363723955202828529166256876758703203323903736175712122072498763582802245)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [25962682755250377395114879172908033,37321961263987309521768161523143683,5427436234807343818367428924420,1726894292288390870002472957599588072058521346959595628240259694802223007675094023,350936555684355638941192705867319153673,25962742176372263093350481607529482,29856964820279139559226904380085259,41216391921714895004714603023602700,1268721554617943694750393781766721711641619,24502874167286566609022247913329685,85508105368150102447628187303475393256966192436247,289791906767859638938543304787067802649,25962742176372263093370273354126363,212690516020836410021178788556307436572,212690516010915964745421141548668556317,25962752079892577412450068075025438,25962752096817538760938691644265504,4555904683533627465186666746914,923174864220780386560074103670743363269642811048844295188270978084,212690516010925636152086164764332397605,25962742176372263003291684005385255,353583896776796470836774495817057768489,212690515951494842859830994535776785450,1030865046850749213279888456512226505757488872358046368577665538733902236431955179998937519147,265862476172014913714006429475520648237,212686864563100137711684613937781183534,180786690570106061398862620982075692079,290171713245603732843435056,25962128092829455029901055595910194,233962301564917944991317048532981879860,455767690506018993347859511,4912455596463262281318677255224,87784704481553708448318568320835886838791588343305214235153467,318452982987148985204094912083050910086335838409623283864786774905848596730946,699386244425096364826998294842943694552370607436447191830214644804,162184233775764140360870569237741704262,29856964820279730161315023364265032,29856964820279139865504664390112329,29856964820280025435358374872519754,253903155390880393044860584262595712076,271179956003212031039719917882912281680,271180037271499730046202059476307809361,29857420400348812579478538015904850,233962301564954213651421278145392120916,29858074087093430806254038289912917,22068687851210498055109441380160599,3723877190198438969444136555608,1137511577891686624730932940520992638815472457087587417,30506011848043777960050183677711450,26449272401929003310474641363014747,1125555034958903081459006427133241683011721240740107358,60517922814981911250648695562741594220349030353832973954998616431313458272,30994037522091017587401644041540709,210802526075902803918364353829126063570283698796658527023262861652430509479014,37484250253795317373500194782680167,233962301555043439782094429789128496232,253903155390880393487528398838243988586,271179956122074826697839982942993781868,233962301564954213651349202946281673837,281815240302993700980521602439204574318,34887487749443295939750941810955460,3169272790188170816862733472969,289792230989302851790598324310127547594,212690516020814649356425727430185981151,10544838505994917615988695301111162089145938901406823224556,2177923469780758495919401224712934495098095,1287211729547928504647561370817046115738516938911126769,271180036964461581656105927390750479603,25962603507745050016945417319388404,281811021314183953288591506789509633269,3169243775968373949579543352569,10393366970113607698764321351611629593712563467,271180036964461581656322212317681587468,3644646608061341673967591003405,25962722379007763540757770020623631,3050580465614582504431130121489,61953216411210817180738702571057135899472126568569827547142428769662702866,204715715834678618530095582415434683667,30506011840787713996911622384948536,10691910169163352806344408622477431478374183553507003209018,16415090826825781324099216635502869290706048320,697487050499446163607837685320753569858344628525765965,265862394982954168886372903193915430222,25962722349988821341376621411341647,30994037522090575153807239197201745,265865153450081387399248813215248291156,265862394705648344612942549387177366877,281811183622980802515359192178484319583,265862475835275876673440246468148991359,27720554536072160999610404564787714640110011191268989562102513644724295045,33103002145452433817909320525551023,27720554536072160999631358114386559557153650315526511152347851519885055472,281811183563557262187635827371307963889,271180036974392908297564157524103140850,33103021987555305858152680596968948,697487050499446163607837784417612519911067838445786614,1644360053834293209694398007047724105930231,19447578397782986851968986377711914811496240632,271179956003212031039557772898600752633,697479741653214797179299402721294353304716167386437119]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 24580594536277942607023806191545870984789244235778418814653445144371184600377042528220997018474250005585159231888533804144854135501449322260764650831477894552687149702330137676000688760894667102209149515683526947353202586740446298730183804901955092344774069588068585674365240381549826697561904683831825844285122024605270558398628118898320536369692935892423346617460857048543756223978532014862719663456493621514465061983255395384827813747944546949392512337686073467167836777347805750106876174923432345060353276598658095848451498732763039866034841590877912121268335368026521912193368406914085418066845275320792775894530092439035487675833006413585213720931133619902182342081704491220675153517731605108583299707926143377706051201735533911100723439885868331867472639945698155513195690431546152685946937300814153010578997206091177520784899651085797179951246076428218207323058443640554094406294104809654132350819476456991454769360881164556001130548908089215017422028185346387408732561689459379760664434625220184636650243992083952357643330248479409450828756761626877597813043887274268817662092714501957705000274535424666465590690574827283368992983645247390976426719789124509775665861448320413899159179634765920879810054084316512958305431130226135727454033150649447545659082953607545562644741182380678206091738977644513038837244038023205450760645701999761349204328128103420711946342421409376851344237336352999771459987073746399207543412110408834132250566672744438837336271847159964073205360097464804236386168739783074031601952759513107394764044515170889142621651779636601206979610802075929382224564629398482250219903792900671436087266526938532177976904293773012861311668636957720963936407234913031041291481142752421001332626414646828694258077635367193363693299024352820014386191738135093018782856642939447744072891556625594740611516797413989467347122927087649563914331052491859190812312274204553525602257227346766003374078744365192730049294989849153855471225217734658251474057104503960937825658890756240828330756756230498504741412487871160317615004837202727597011748129939403896068161671293427915523482892076216604743764110843627129439872322471666531389338717384287643824295033831469396818558347770621089060545221265765225616718145519984209017885381682358945560204214073397633107129471057287813299431835945594808442927772458128881611466970585990071982930814537288249761322968435394993477465587446911147947746734096410315581611615138079776682758928677370197385618900707575327181922761838410403830344894912639451879218098604525825263606127309562966873697562049617067862901904084479884612393390180770154608027124592007105998990673197856061213095565927519336166784287596650416165680254144762175658424599620495885506520918445109928835728495046982226505366720965754172517010873669401002453783829319521547827565202862268587617573039169495752131405485605972013310496401083598102185015442473478500892483170976648901823265713299378930942040440860595107656715049760915065969665970516855421385139417600132804494799356044196558837177256953036976495422234961509923160870589573071050641523766883699737058799429662387613270085461117408749176385260548882379781758641236516243164190508133366661846173452803946687587979781412538459603358860958)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3383856754891621215772754463475062821386588459012132870279392109270543,212690516010925636151978058582066206229,2341300879343272075559443289259857728181782,16415090826825700055800632573953440793757128222,28559851265248772599962280142050848,30506011848043777960030401059362337,30505982130228837633523022038734370,30505942506474107620828778805761573,37321971167507623768772767603922473,200727545178482882498184913062997464618,26936109651121710621469832621757997,22068687892318255800852101250422318,228783928306759769651902064367043822524830650237994311640288717317888493115766338386925103,4536115777825355249546074101296,54455112777958980425265,6282065832356608037413593215239719256203428743453814929052072244844083,484814970777868088527394356,21905774902143333542426947486848565,23853123972658047144816119916893750,36672854840491326993900825301063223,3288105366537777359709937374777,3169277632975053047279622985274,3644649027684030461684249826876,25963197755239945819331059543709245,3644646608061449760358647895614,3169277634155644652601455580736,3644646608061449813135206028866,3169280050826692261144004302403,3644649025913052998207131883076,3723877189608053087104158897733,3723874771756197649870732564038,3723877189607836879129082041927,32453915507237153225034192329905736,3644649025913053013605127525961,5437272044353652465894066198090,5476886125610784634690838173259,32453905642403350847595833983243852,5159845313771883211573554452046,5397655544949697129464526444111,5556111869978225804651614344784,5516497788721093635854842369617,5159874335076400882013458011731,5358043881839388128300522247764,5437269626206829298261298419285,5476883707463961467058070394454,24502874092334789106400322591856215,32453905642403350847580440816522840,34400779244806634040597222914266713,37322139526144040796913117822326363,24502874146737336648951355551454812,3723877189607836898917606004317,29856905399157844589160423312758367,4575714142308980675212971578976,29856964820279730161315023095764577,15903211768245787010152249087956578,1726899723687369973529437032989605174945829577596349721457784580985765036599711331,1726897914435975670087385215054744434668547475925486367568575493067868482034898533,35374988619123491063346348387079782,2003795266946496588842850655980383863051879,265862476172011286936547585587996530280,2003795266946496588841817638312256127669865,16414829489969284127477428128339126327112668778,1726894294939106340849068031761049040656070390711613903621262365527767803604932203,32886730854124797821054468377034102546341315057262,1287211731688832716795413882423629771671471279035389551,34059140911126147426211258597384903151747961313857180006247098137748125510216970671728,122047519106602082881585457265569086092315010897521,904032306555553959089378864863612351303845885512193650,87588128273402520507124119655136813270384987553759181552391796,10715906308783411675815485274044343628886736432974743901813,10421667164937161015010682644831484265631938521515492284022,55635704398676391728759,27422946905149825990960749471700600,26773830569670458164952863059580537,8762595218031459423623622881810042,43893452080509369971880380652951163,44867176101329992963947234995574396,44461359499843887198057044671305341,45110396607160740651623356712457854,3169280052007283877461758482047,3169281252668782003083959244416,210802857602366969869781908851237465697345721241596867143013244633677401855617,10794834846150292915268020629002363706244437634,15239536023119360238428896773848943571830560722913689668295271570142460499477495453315,16772077008469367557939073700137227937635112580,41965017434389698994899431035885241410077246356043609283158967218520299141,212690516010896621932307325074059073158,25962752096817538832985289760183945,350923899094260177253269396172833101450,32846388304127301831636190651548805130629463454304466886499703676121437036518856464011,43893095500583696027472894103885453,44542112798440445962242664922519183,3644649025912530536666133599892,388070205934956382462776983,33103021952493062383989320865027737,28559851264042208053654481267594908,29856905399157844589200000361731744,30506011840789337598651277476894370,59744657580237836768759580695351533319627563329060314016440135629437048483,271180036964489387983281088936362645156,44542201954304300019425623144568485,5279133646005376947520297604777,228898021937668864678318593975591258567002401985216322265608626209939604641476,244591987919674398055284643804702349043,489428234897308358809874656458902758561681025649678991724631125897937943959307,43893184654028370315877685861259020,2204299719936434870383299442272491057673475812709281789740715004844454118693763616236790781717,180786691213895330479694563797010487062,1481023850745346749501718801246537436632857,99063207706,101210691355,3179184781248341409571515668303,68035213475583101441874,229281433779538608123981335322083422626442134799064499593805640846179930482228744876562310,2308595886605814757216916190020372488525703,25962682755250377395092883033855880,1878322242106330465197417357964717681865129908074899514029010725898398243032015530642068674454,227086782759503143913978401408577682092749121934277458474631895510003213408151,229281433779538608123981335322083422626437384740315425194186019394455105314131078579066776,1287211729547928509964635652851246855308149442338887577,289786876145961771415217476801295685532,227086782759503144717300375803340298690958816766874046051996495413902161745821,11304384596475912997425090532579007123482543793230243600289,1916619174419807798114132887580367580010402,1878273505521980277751655584290207168704560239566277701671960236197942000764802020828002752421,244591987919657471765518364900140160934,15386816557236062435341561662704398898665063765767269587199849883415808058081628751702910887368674,50910422256348727066261117193696124210534226713622523934796300991729244140,25487827474020329087152599034793280381005284598961190751104880911328437120327629758460992584745681119990629693817512745031450467192281087]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 43820422233075465872314543386673523643080678523006773083837237565486782443602195985414734156055863480295790427475533274566042276024788141113907939589789497352624549225770509747652290331457309519872160152813817582124289581217360611792265589644968663426247677725817796495603373936996329706909407455442652712994273904815077090042041073813693380683711203471484632243802923578274166757770103453348171285327984065928902842754454313390275631178838967535615662255884328425122103062438308711725454991624458347458946342418806359220767578643380879319746173261531549422354790948696129347554631217053268155829986756175120100678865567974311386004659585536086655628176407954884040342735065081409310199294491968424874608916853767336653062016123474160634332197932271720448585401389608548036637367365955770672727979880384820243870656230123124673663133245505436821510218708903050086921184476221036358625802929236007605567653861335033458757012622641737162556837404487560220037969393842212276075579740904241813953994638129100720798739684303445497898962144983521842734317292832671852223903777285190157462092411355177207554936072760987944437336291493921141190551470958605952969540489714153180451484221099366862259620730108491100684406979424105832719336832388212774319948485004057333009019362400074489503836405438372836326748348411047930263277545242035597659479815850074103134625674439336768762288756236010953785223313508982782692636680395342517963105221268685803875284520251805227693372140528824188562766670759336339283544787957954447277466939131527320823159255669497409879048409636191958976185057368657221844220351856979826732987136310222907595396326953995746382342580537452980455658547258597708568108046680209332116051385523551720351881807674662907580899489707872738490036373184787536676417213624926348635485483545478174110335485433453115623201609690969749738174951914018781584578348979324994464464310953749490668282888907453410712832029094573028997462650565508625182561942704322753619171806270676417431752497880483491807821869697673468110093705434348760310104690066479866339013802105488827103061560842135698773652072936834846425882890028743072469795084843860804191856905431251395691808331740469676592490224478039230534721026271052649916475398667931173475729177503361240310892802803501107006275350673994281764537455396345292837191923363872438626202332640552072330463546928326784874647416294160199496160674495188152726433404921665727287896332774230119542840081321651193423374286479363431748428089890453144330238244750309498095317902438508183107159275681901278121230119747556808151306052087708075929447044728651469491520484270288575055739458136089679736647920644457552846136751707548109661911517131884418511415786570124045266862071556673976162424658502325303289750741242296457572780272536790267375755934803194058057360093208952077017613632645504665479450463747716352310631245355356323008473618496310369918528911033280747073519031309021742248962527988439402468502534069350067839024619405964444882528904003335219584173567455772109347104446311430318088503181696491107635740248865601665633596844042742071454058235240813319039098104191693796566555952405905162928160901494828545340071428006897519883925794440951797293076522619784526273445489400386052396789242931297394519731471867899763282635113644013114324758239501903410626675748404137676083468133979262066846971865016049567750004616687908875723031533595593940948)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [9991675835614252638611677436961386096025933875,59744657580241653516333910989429338985725996477836299036774578335683876916,6214684069854619690331596726723717035984352673818502922717791088187448,6214651154338831226732511780089508241504592594093905820943717353396288,39593719909542588444285720059877441,27720554536072160239480638558548848941902045055087184068228070604006496322,50910422256343906448296750381443076554146229379001461705765743846214604877,227086782759503144717202224251534277646384857212540000771116971299488572643406,271179956122054274810954279288916678736,2177945404801116451703865372547618703939665,187094868518552987273911242206696292330625631656018,2852991839125254902354366276260814469273684,2896563935017990779398043879188531699062869,227086782759503143913978485218389699265136877835485324084312894499634761963606,228898021937668864678318611934523378089137460872095546683294371742038692730967,27720662392315683544792446442246846368240610160818906716504812566630111320,27941653075146317339189331964915146280872413833650471789132418859842934873,227087666263920312634324948902370038805259989993200967382335987490651177752666,227087666263920312634325032712182055977647745894408832992016986480282726307931,227086782759503143913831281836654556762346720619671028793004496554273587599452,27927725620669221244240308973361370902927572542116038280408140003804740692054058997853,228783928306759769651902084114303713912497398804280973897750649062610532964061793196709982,227086782759503145922651046528438250199967846224231652042961885238825502120031,227087003696271020740446644248468526107919999074584628910181937648206313953376,227086782759503146324287459919638282676388376212905458468075288848604872317025,227087003696271020740152405104622275447115196445371769546927139736747062335586,35421459800942293981283,27720554536072160239480638558548827158513650131885858920637966729719584868,228783928306759769651902084113098510379303156097624502328494777110718880718724698570233957,228783928306759769651902084114303861032069321929611376299065255492292160363017522822518886,27720608465839527545205903444459024617703690285297857071328639509597526119,27720608469131340128870445023906733963864561876564589904092690632712394856,227086782759503142306795157863048864333441718700796096987812480625299319691369,227086782786468030107662790072245407555723996461124717150163085085935966361706,1629753623346668027111321633305866421753315253163881429084119414575408578426835587666062874731,198944534099935061903237504065657522186683990864731616437850498037687709921432273787820140,198944534159226039678520254414488278875489419829462250596204300725634659674372904524978285,228784049834725939427792552668769257341970430126197792348130211387847419672397892749105262,228783928306759769651902072595771959783627026844827098397611720613141100927958479382255727,198944534099935061903318382260154416784861949755023496095915452175068936067608026054662256,27927725620669221244240308973214230378916974435889401597775948501543971948875497085041,27927740458340568777806708089277648923738252992293978460260060341302998674890007255154,24285221447745979236235046280314960999342282312021755822550100285656311693644575283315,198944534099935061903318382260154416784861949755023492772520904488219466005295721269958772,30113265194176531119127532275297966547859246972883123129180089827785242299858425223285,24285221447745979236244919709491505953356377182745145550927103745681079220491258435702,1860297638905549368436305920361489203787716674327214445787754675031348631372568695,1108272413405039589023507460320267808546308576032757825889308660313984931616088928767405463672,228784049834725939427792562541796748388778605735317488447211942250445873557681863941953657,1726897914435975670085978555775754946323025231918693281213464508968099524996667514,252655747322442016975673119010882449053343527089776494385480199818620140091043708763641979,228783928299349075940713847607195440591156565098110765948226431418501564485640857213737084,228783928306759769651902084114102846656965025019838228636208003737295257589838944092297341,15620436065218627143529925903936730932167500174338456621007067779335740273907241143602503887362174,229778574794400730358589324915622738100547381545033316019324798448413627307495588290107519,30113265194176531051717791977058840428474736918998614714134365445512358258673555085440,228783928306759769651902084114303836512140668075389637913214835840139667299866856903678081,33330773477172030222703792390998121820399860819458564065536781491921059287932287064194,1857901652696130468774934040406011497833624699037462512705291336565590037600342408133988325507,27988456271916333999509440346934011551078782316933035302024660570612195472916390975620,102285482117,180786691213895330036846605238414874759,1481004571746467187767210688394810408147081,4650521555840157125269676448710037868905240999920341047242811682003449011610365079852651914148552864784249029352958826656,69298171339037375528658575545400945383441416109648342183375287805992677624124627853055014360013084506018413648132,281811021304280432974074240026029594891,92608853351568924810102172655633833981067898095129406504474904,2510135429249827205772476926737871298533658,30506011848043778176238361639622940,758624408488665768655283654680406546295161338501754127071447521570,1878330697694167403215502967917044282552425521462207322074379031424877398388107053239940258277,306403361729910175763765179780325415401,8459249425292401477481350520590911529722145791349746927771996967614577276535752398609727223299721199947454975]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 282579241064392732276998084899134629929378792934076325396024591777180569447779863782262183404360040498430633926855846328206479294926930092239776739124861269742994095385642663139265138722946393689554896191054828582940932155056939258939123845682336286864015971770270382981255179759946195305158373648532725858352432929332230576233964953556144054514023048057984265301456392462716114290733717964927601051525098079227559361484566278118959957183694652257361908109026444977771216164526725872490777181622078265091816024127481040595822349805028986512432928481637490381936513687384413778742455581563337625788698516623318049793231157064308157820449728179458950957073650730889237139697533408671167153412852015570761742371074299791572331525903505990771164078815993306142232326386097516600925830821142538875092269664342350311339206250825510125128985626830090511158166935486548146000661345262696917111448636908172271737690455688110614250911574004519442182601770851785293740661784492318821154991229029671318504375168384927569791553067882661717138676615604459794054205014136330042633032778983791614950150748779923358352531791241152934546898744842136510216161287687845309500498695822197952218707986160323420742985329013557660403777438325396545472799656657994886938144004164306684135537841376793784436459115084342893013094172650479928643621720398064532478477552931832995774894353652709856291786240648642909218620157712766378038726666043758564618904202507827496541085031624190031886678715362443523621163044288162647069391332651322393296239661810012985158266288803190045948113700849559813512802201057087880152211351739622235932129049297810294177135986573933454206608590905605185486654796218540012216757032787769181597547821606214068909470392414093668685859457696120486319286841924206134023427447041847688090540364028740346520886156558728210950979301468434404757846951483087236419249124063608024379351311305030420880662237162681761150043568958734872695797645013060504274449732003645598230889707636741289528016253017268276755622983962986987077904289086689462028878630184139998341032920285586920444454391695535819710973423648501147119620502270109393357381015788770817680397862597679598882160541163110714669669601417359930934525842198232249165848187549156329940947370181297760796216571746116064605385330478112012262621377223173199813274420610501466061885667587125025815836354746795695907235480724735276512536833795179600319001811898029878837709476458069861300024637125804448783616952557745764286906631545136451973054850024600844639763812718255588761331109265058232247086780581014249399243940377401755600647911609624151790579812619092448596213046263807758002823472084589421479948442260371697532138443248979029570608341321685373682528794163823449300115430140805455957197895503077337216893616473985932571450990828689201823633623548089476908536513860950912783619357685070504064414233124751525855216758814732441554768412468273652187612946204468003651800339610854913125029321038586082838286125050426628848389236642982657861924492838808420956008096856106122871800)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [15387285077003681872089518988344846257314128356384103887635347462679531871590267848670396704463540,350923493198474048044319940170211465910,30506011848043777960030401059265207,59744657580237836768759580695128487754687771697475303849490421018046929593,212690516010925636151815924593944468189,289792230989302851790598335305243826910,9809162813379557668365207738423880430771185112591521815263,30830500683885788332508126117272420,15387285077003681872089518988344846257314128317471622615283192017821444819730811199683798398770051,2874765256281929142365813836708087888944029,364890367446768142612498218911770254268,15387285077003681872089518988344846257314128317471622615283192017821444825775440297756944272301003,126052639350814161896157339552520980549790768794631205171141785245772894237014096867354391257760766954,893389528489506192377788464351904834487797416433347182038847199966403867571606369311187667664676190428747394812661462048352409004330611960826057337790897151]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 775074024987016445103615010443712626473813221517689418115822222879617809970324626192748854760969374112116100601639853266425504285951838309752281575467697300623729223033521699125266854653646318088176182552599546906920299102487198954430799536070307253650815563358688396013216373382154907565200557230803659806728827692292337675225280618771876645833098859403006294062907970515732116134246845611250442875524169927830771452870969273597329202969583039679869972565348848895048819692106490610071669683697662826277354868854479362156049653197238726751413476109583171238339817082699563625583941668754410549303851615774699822005443997437956287842714138444630510681746063126204535999292687462716460539719815538169649649043335453806043512770543281440067952242632845368767766144573951042586001168251522153424390728838735079990154493431915492384528556856621814307891103091190018001267656685698624024100091907349092111811275704583317429881273847426464434442344081243006056026985340898497860977612262862151756955362414368085700998655881315537992319519789844543148477088287749458295979482618765938336996087743532010997545786062427545348505207356003922028799080865234398722339738145031173700891457257300589425972042872708389608650692640914498333556654807107976125241428872654312565765110092815043555042280522997280118059203866659350375867053570339046775140872483814959103526858237317728467957108812940279286699675181827048861527850682278441262228039984014209697930930736057826497643927052333051711831063110616960423197235929614377172237013538015003423245469264593221042863428821869904260008041350341229149783800331852090271502976321898169768788361459067189165764038100992782664807253173658502728820699154161215397512376817760252765208988361521909946123973899836452817567285613287957794074196484747156448565198756565552465163661457753540439681435409784344861958363048567369807226517306469160073032223673291009772815186209036731916743015515985087042640543358532577372315170402724054339279216610315824090459921814999349779145617148275863857228105974356174538044079811968701986553238332351586923425519309231217673593020572546927537124677228628519274005633814156772482837629839391917693952249770850872919600396385018278381577807252628984060037242976064293886136043228433963858223609042565780789857527562044132402963416218670075878925332478483259963347954084738058662977078711528253058309420374061253508609916552965520266670594732100677333174679762120555823103742943665882967795597535173386343936752817006574883935893699533923279755335575332725742911551945789474990950997012738229957359376923883759535463467857127608578384358002472126039892389899531414535135174003457449989422556509603021285047602382871296758060296380446747150997203295888763629173698009497797345779358296431499017293237679654054822849925888346571623778048866131951520543409580)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3169272794910591327533938547732,233962301564946962457776897199837289499,271179956122074826550266030353585806365,30830530399284353119635293014465567,29856974723800044570458016686971969,1412918410965138378109430670095694985932200525997808706,271177440786321753299694849295800605763,8477792276934673026862109181135773705546676893470627100069330670608322165874546288622705839717531789743627333,25962752021863252519119547878775879,271180036964486970131641859677476363336,271180036954583449817358817478283369545,2069001871613459173593639282693170227158090,134829235715175826989186813722765879493314447219797,30912610761138479074920719912049750,25962722369331634455210688206871642,10142324025361441522929803233074269,10142324025361441522943000325823583,29856964820279730287415817493978208,3169280052597579674625787305058,138253991913213185178547718289151761508,125838018347699139825550137676111201240758568561143934627592640611325309767661950854405221,69453588535388801864904662836622330290183650537240065468964051347867059810461105543000160653356932198,568963797382053903110020214743800136162154810289820495532504211172105627618592038787864385849098191871079,568963797382053903110020303677552424603992092252816872127099688164075881361747122530638478176752683293800,568963797382053903110020303672124670420992895592336982204817442483453850830545221091288903926381755341929,568963797382053903110020303677553087171641384146940465863662466758519316668208450887747773779078168026218,568964344695357060406964645489586990214874402899206812837900696629027803351301803843332347623483447024747,568963797382053903110020251802697108853985834387139181971479748493566186461235761210750138233996089334892,69453588535388801864904662835959668281078421386407047571632652335724395619127269541700874465236327533,69453655358319953662959551450592226354785446591875902810642598819932345652472609106286456173446143086,568964344695357060406964689953749919911942735435867015818554945710265973477512674067205245064501769903215,568963797348679105673756083640131425152449875601376202482308749390132987634704041303349678186907289361520,568963797382053903110020303676647798906825559476070223806719313883972209606546805624080215801690861968497,568963797382053903110020303677552976743699835497919845955481197550287842082439134340929521391241651133554,11330096293705026225103510946061609143865777269,446097317110909466358946935,252655747322442015760884877198424629538742785208304602908473987272075152897577699144637562,2236790344840764976350808304050580989109889917062324317256192704909009972374128132088099249276,44866740315001141342709766756211841,2373971310124390039708249346692825772104836,87990549363443588043315068865755395761305804791446375331437705,30506011848043777960028201499139213,226794635338883113864127690479048435960229531092275956732280005394379310930509600470080655,19960139378827648578792758921862290,40567315194272303165123300609858707,120974352219143707451026935364485291157,8478221256761328352649494975079226642257275969326385321405426025633861360190789327761246789934231,94535371519142699844530587419290135672621334280762360913666295583531923952410556747360780992490615520377814440830089560831002160465646296221,210802857602366969869781908851237599501816912425335716357322880523846437739678,3733735970368301969457898134690,3723877190198438969452727540904,2308630448562124402059210426025884641402025,8386791446458905664085194365116777850200191041177756212394,1121690325927729067881285032815872747019436,303081509101040876746742897576557943982,16714508108865358656111707921325232,16714488301824730090027308998466738,244591987909763624186083913830461119667,45191149905757299415808976963673269,277024282216271564721632525252231180700458438727726878237396392343941804380452269623352503,27098557114181036642074975015214265,16714428879495689549535008101276859,60517922814981509295305620545476510363252324891570266352879894417758395580,1857901652696130468775044400936173138584505954759900209079201159429586099616968498666355825853,1906791511867426673172771762925255330430982383417513197325770964124620495901502211960067071167,168165516615469024645467097897320979649,285803573664171828623017455461854551234,226794635338883113864127690479249450419143640019221498132564446047107322769809582010408132,2236790344294344880819318691104545958250703075015112152299365502867923251998145834060937960645,204715715834702797636837746145348459718,3179183572912907672899575454923,16415090826825700055770409428463068463292259536,1229688496224357306991501585231678556298823381235091219995166370938320545520877761652714189033365924748497,120366430704342491843272006982358417216496114885237802149166653544031066605939842490997970,47371563053654512606419,3179279078495198955583523265750,311059554472671179879322269065293733079,2341300877963998888197227455792690379529432,29938936276057447385418354583805147,13732465152881297704364014811889153839608921599601142275292,10275850396976412674951852635016644435830615093507032405407387759606689183922427622776182009179961522801351903,25962742190887637160160638316092642,673058171507957068152518749809070546387177790715224637763239714020,33103031854804450847416890883316965,273045696324993271584389488660222944346107764461129235906624023360602240885828230686448875,1104521098978861947449668380842029057175752682901150962,124955075676757729445679037532700920149389070142418971582752045755573606958772673482345096534216154358,941986672533550431836393777442716497485049,15239536020405041165525786553537935408077330223042569373026579327134257526436105821444,92082364753161980179849033908858273933221410938126,949720950865583776201729744245231014944520149760638207013913008617353091546537682455591515824922096311572,14767376979867085314798589668498710,384491654026026758008440813217388155074903297065460475291679651354772455038233,167497332071614554076065851949775330587,348932653486757012514218377358037032221,33103031852386599208192030580415775,25962682755250377268998695906450720,20122190606767415188096556566322466,19472896063534011311538107340725539,124955075676757729445805021137361555203718357294025315763907055878944569086099296648767438458451139877,1132574708316795968929658889488231364566311,15239536020405041084599869611824466429516381143136722145266542563271699605391130762537,25962722379003040868005932969008426,8444846464796409009059770074769077738216227512107985041400588478278403523148044071245702199778604,13045727517036719139707844584805412741384391044381335657776,16415090826825213277970147000060749493430132019,1306799945848722326483724630578071373389109,2308643074767632011754536439023543803714870,304683694895105715256171831,17201523623840541539299230637104440,26123742508572972948794,44541984052677983956524303715147067,68633069144495302271674375216118874545672112590336353131814465908428431444432270565587966960086555964,309095864661140748420626384884359087127968990143852299267035250376329809761040289977481085558566905213986831192038720,568963797348679105673756083640131425462495847104028501166708325707449392740359483652078950130397562903873,20121873692909170307006286280432963,28640545140307069604022170619485511,159521964027565905987051476491411922251,233962301564951799341646976434484288844,353584464723875827563219733036420635982,277024282216271564721565125385563304100971771190009329160712299482885452949249510597729634,33752148201164298569863639559806307,696978714186270099941170156833281529617766,1306799945848732230004038913642264288828776,46807122246033229232986292375556935265403332846083472345308589,15421661226336001025646328646273351591618067344098552608547923124939355377839219252658,697487050365641692417302983633261317333541236626726337,212690515951475500046591039888205815234,40640879826625841173857949492363374413831268970243067656853113287807114706,2703769857682865580741826780628,35340338617475521978669271410680730997033886892227813695534963671548665320,30830500683886526202271074499337705,26045109764504645928578820706049516,85141926832497876278200468485785113292126254833140,43568329291209595747317273659973109,253903155390880393044806541060623801847,312791155502578167189336257550186368141662047813638264599690671112391175265664805018556019116960520658376675387612665,19797880099580583540143125543132666,291120647708517916223070984791310147067,417977713240346136226209628347393760835352576728989045996087687918135978532351]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 31089940070791594284989672175814478390442520739693346567457341658426214076905515037602676979643731977657337187176513602708561977016918034518326137323379985250792204402798974562466483107558350714577318844183178565343402870897911478739232127734602788727935473953249246755436380042526571968801401509890679813421116454046556536610157582374609986987309686810941527450380638657477912338875214246555756670840326893042073466912881752345564995649047571837349789878631041675456820473323186007650467076266993136715621945946306947906094245782142204993948220042308706283051968164182361136144739140933600758007045303238607791826159630165118899542601832619626218096689220170573683220040859844030330848901759548506188615239219599514535148745495142860452271779398294633395923690757568345491587035824052476448499870985331736090737554976966194899251617940446047044028534961004042074368308026240556320419339854868253753147557196156412506648477146567532408891990241995654976419607707463202159660563202159987685154020678816231120746225843148672234471322678662827868962734676336966950250823081017432748708576537934526547368980032646893460374914656461533900608691557359028289133163284518625658419702509951364285662920841405963056522164599516436923961825209445775402757566203894150506757118853747209818296679138940555799438626138671110060672259558574816973302423322126668243248726909072978765536334514967934733247531772175919037508604903968912508068033826450903481303129962068844228012486461607263455345159004458752111919500663266734661991109789066320980437845376978568668519236147801964965240363021400025456799315630527381308754462562700444767978390375437072728224598163832857362923930977524436706916925633390589505352234138555689544588359369333454770335323670882958927836467243789507816296383110444654704168206078026103535849550158667158085634061559832004499216931645258116506278186343952070198505207888745695559347296757839308619210801809696266423232540479241386512295735766865008258755583937451352590513352153025496388390729916548962027603233200324071870310547486351892509353414448971191849353745062294106472321134820385718197267269402144526561897206949779650514511391904317910522084171297742574032693079998977256474073225833576818425845691463123185781707659756687070677908296427681884832147508536476492965930970752394652213059282733821002830484089993863773257655075253812787174975335393944740621891281950038420902313171690392386383948797514021668549458307963900713003442082128814741926904556201141494672598334624019043808246990135173302593466526228113241899067083036191857179507111124855074462508591713821678025436388644297070294350269183232491924189242222500581619747730323717298329206859807669612369465113364039501251027166415354026551105541151984721650094210865593340472538545329638439155201587160247574541067773294475307661394292621944578103500659243171325982631897626929248413223327850461675650255518470056935552759750410164134133507834783217610530929555792900060969096833814851145219298705734089421825965249054022643094214690870219107839199085114020501326304007489254055966068570208329814343603685053241740044732426996257039383668691538783763626027659964655914439051462174682724289353290014067252505000955220114564298974681829596598712576435914546995450396692230636983152719235404628166403862519746227100710393960017624710014630398066153668436201098040606681537169019506084986431364139756)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1023778252741565632822899702773044171239086309555412755,4660951427333366291470854380203709171447931440715308675253225996427557410379722048248355417480327992728198951,30841766030571535127061142235964083751019597220460362923925630273442942607453672709928,4660951427333366291465382124738270808358360279115163367546296082309935305858030095635614213285287408240271145,281709381577642519368965930,28559851261625537006045940329488171,25962722379003040958084526076075834,167500901706346296382772437250206113597,19472311680877639496387593195003712,69453588547614001844484900349938278361986712549341030616783727010245198532695036766047258166136250177,28640475822921966315292096713465666,362235156759580766863855809095406329667,3475826153073493647414853912141860823457191771073799445523287131783678295132249980,249914336440290588403650909934794317693,38182550829009838398290769076965038571131927502812849635336278428599764647784336165654957716278661365005117661061,38182550829009838398290771565281085550775164141680960899718944755776397590204141228331813354054873408274117533612,38182550829009838398290769076965038571131927502812849635336278428599184812075620757248231541361591350881088020410,38182550829009838398290769078118527875903467063573621504320629561002466679982139785659856648018321515393274978276,4660955911744365038853854375843285931343932001925184447407621271915815583127298918619736905251171841807065071,431233150193576154944470678384527770706060557212542229028757737159531577833450548293796773980486222023826717744114860253944470004710140800364073070423636360845501407231]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1527115309459703348665764338021740131176250588007960413137874376997477344912818982695968052821955573907991767968918748587421753024468222732449688529467996440414108454664210503842193572722304256203319906800024377808935614926023940050935660158929603913142081404309455867342295779061227221335614971039894712848729017854590308190338390025607529613437333166589277053578387173914534487136926224744518696945357734163773830484992478525921534250070877924047039077416131650058560573242462497400308616279746555537572829885930112054330236122798104486859353445422060166656315719961963209437722610469009573056173862365138975565915228674996781155653487172486221728279743087677265566136633988687628276278620883405823315494676744646693337225544565176734959839453605070267326036405527721167003756945151796809021745513420381073383504266411912966890509561311728591469087825953691460275986178993559960259204391890030840921199204597818245149480472425278673047845546061416440414347000947434768605195935089993234707247803485057523300296316707164744075820940019834458543944546116485199136370005628216066428915255089628543881064076398615677529734302554881409234113463925586277919519647204553906467757522602005457820977971850303276399622959804405661811819852856491492065018195873997063797941853393541304118178788627181183060884530251840386356432331001918842481991430881288068912251182395084501916485296033848450217523653402679013176432437676639360592250191112457767163716205974203686821293516741278782718011811383142021673002840785965032912432655422301866239848257065890006791068935405538584455701691500263655909438317967793073653892366708603176877639254603350434892906554206867584377942706018390607275507485330997382738046748248779790731294923534546144973335458414846331490029461981848410085508705455236565844809830934964613318411414038140653555591709872301415091602371301697242956195445116021836933515188310644038757969288217005367621231953105109828362275473849324804823688509281461364279591539746716962265317620666590561504482090267497238154447043743881617750053017273690665595617742521136160838473916204761272950443946779754027362822533724913262643908964694424677431717595282124573279704881420667276603273905158330983686960290587661362622483763961646585224237156688987257379453536201144084239258546335042392959207221584820332682325046902559992620380091752224315944951340637493255972715732697687256150369288502046320388013411129554320802292017212994074789912056419273986102687276145172168690035050846321061241537989452954553393322038219235048933213693562526841076895229358593210112130587306583176088322134185491561860856819709738181967071444022163576117361532534409631828086417162823779013965590156054534395173993945388888226371263475859417890419371845463254016839774817295720432628942071367442626610673801629359239898440765656442138495614335284564605551061732070681991444795153690541652219249018775385058100972719662190889)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [28559851264043388645290593989173274,5476950207681667727348360912991,45110396656728470197317215730114658,2436540451517046901664355393635,138253748573827632040485981406441775204,34400759436557670040780546606637157,4068697934225101345544896532104262917529279883193808703708218477785445743346327654,25963197755236404044468907309572199,3169277632975053034082530238568,3169281252668854067275066941546,3723877189608053087095567917163,1219686991570862150468904830243320515010668,2069001871613459173593639282677774916886638,34888131550802225155689387042218095,35537188440981190927180290747736177,4157609974502703543238679028001086810516108558820456523918249372942306507802288242,138856393785606277432975212465941412166211096682614,10741033857842234868568733911252326580730938537767035379833,1254376269162159750360333573609525271597820901848490908831418063319452830864323398912805700115263028207738,1592405421380752873125748561815830251067470930804252795,11539962343645349102115550222081315389724283969809180104118932891054759340819472669682331363493609138881677138616550002605525070025695356,10029348306475493467270945805881005114625541306236490129533,2060145019191591904061881327742,2009110178921453277723011679075405555900543,1861975724648799440945372544716312291464025736191502474205238959846705154198988999398849257600,1861975724648799440947249846717142391260241823231873253951379724134337770921353176984417738882,14604483842678171126063670352781445,568963797281905064876145278898714698285932651259175215764928720985093542790303879807335041672351074853029,132936836273674966726979666517144117414,8921299992337240414333398960455116248431993003,25962742186043669632255315518955693,290175255597014604755017902,350926333013140101358080030046031257775,21294430418506025786934206514259845263562551551954648928952496,271179956122050645967460099145922781363,271179956122053063819099328404272193716,11574627622626413566241890029462239166208865540612387676342,1165268402048490607071945251992753168588984,271844407573464186166708255270979117242,30506011840787713996916020431528123,271180037271498519054347108591663325373,25962742186043669560208717403037886,26936109643867417779956117622104256,3763488853012987520906568310978,1089019231019153290777078139307046577840323,44217762628805878349397486129553604,384491654026026758008440837164092884182385105344967336113419429486545876033735,282480259840127418054408643319870988494,1069699889406013868998261842129,413439676335355808872957074935990268022205941553445151196287734915204989591769,252570520663333108910138647590993305818,28559851264043388645290593990746333,30507051718885703372968550540681438,370205900027974678770231356408006353124,1306817891319626282659812391102177872716006,134831242798593198850035110392935510854925107667182,364888988044835015278616128166884974831,30506011848043777960050192268566768,2911754666534079754208972742897,65538374795083787319865469018994513986886829993945281330635809941604292445560282304976167568640176462761312035063,106066542606493086379902592935316510124457564058732461224698105,30587141479201287246537743823053050,167497413646965786702039256566940836091,1726899723687369973529437032989605174945829577596755409263938871526412778397409533,233962301564917945138945061925138473214,4098324424813008913454791365920342573509428572632633832959885786655795566607606016,1592496034794521382681532088442474977773873690062168321,103856217867581424522463737713902342651320371877544287969550595,271177440786321753299694869087009906948,2308608514839741603941840939925627305468165,271180037271498519054347108594079244550,8378060199794618912314610807245633486912598729080564197165906426556507954010782938752918924566792,289791501119667565757524818067067642122,16415090826825213277970149656391896107605074189,25962752021862662169265993107382542,30830500677841159234443774994194704,28559851265248772635991076624146706,4040897443360881755720910545172,20446451724509290410909313744773403,30506011840787714267134203002626332,3288099321908715335158465962270,2220494056483668992130495977796666853291300751007417739508182506211450252924408984810890207523,949370178612695976843180762044242292118664754963752595579106898806782997218233832302538137894,25962722369331634527283676212896039,233962301564954213651403263748223279400,30506011840789780032247877854732713,10055674524919217231712764893878070156328624187103238823731322379014623150440459325359871039149479481138487728,1034939118256998089917953897422010849154220254902466800687001463438927818341780112429639901617,212686783750385253642010752775200612788,289791906777763158809924318839562707382,171958756330813006493567981988676126003633972339137124741367616773792191289682248256968063868952820123558482785471791721888195000,204715715527662235232439632857025094073,2177945404801116462586411520497713007829435,4282233126601633507665166631010172578967134652,28559851256786291736534893338337727,233962301555014424677034017337763701184,60517895836934292014132559414756762335490795630286270796584312163953713604,271182714549602470915340732974861394374,204715715923878002532706965746575614446,15239587900689105179184469637382362439662659665829444865175684975577111541899751858674,204715715834702797046487874998929105396,27423036036831769076487460338377206,200728275761249002707384825279825781240,233962301564917944548541147577282634233,25962752060549764190503218990457339,137395427066677095457646972267588914289944867283454,6915609767685017571628118695182258495737592732619732983741536020111871]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 452537372795709643633507958172642966645021359174896798757420131925684244699932054495612850721885282022167822786919127710573807202625752589085454096772128571332306787117205623443512137801670043219424310525731452080474148635481378899550805771934820234569494382136549628951375221736409467523184727868416706179262594712621906320137178238146737885967075781921399617131000253546430181270800584329189804434492789307916420994243427099906688810344518794474551046391231197403488384631588606759521632232048247391115765572350975072168663918159006360078954087161156996877984038404897986242153934799498833533498260137980158724988917582187790440394472773772639388255599659979430446041900626146320450073527815260465009613179295405148696504973974810326221291464456632961046081138731879917481236557282247289739523242850448673928734543839564207911104144396699239514439667301588815663374960768201050480668111114110895714632279914964544287650766815429167542108968501279062379809387651218643757759671996483766599832269608704632516950317461079515441802403570506728639816203928879928681582837635542394969813667623469660921623119694945583793665593603604394567179658180528315127782315120565390173093829860493349864126588224990157668046978944256142815382012826970710414827931082680552359842032364068707787232676779313545058099592389516569449451211530823391150382822859112273808951245275491642221134446414399359437770331155534206847962342778828966870094988115656788137397894681860455899493626384999570269417576029431411438782067787044806624216254204663700194715457829408294662429994964623657817068328961211523752014681031015709327153723151184614126553207675975700353077710896959066967968963634139524115420161750505704964146734245884378904889728692066919139690933481952773641948463312503424977957733662505968573076357191480971950308504441128018102230162049034011829736359181572133222585928975773048939592637446304235163147221229934788065096461683463152993898451607798070417669740833435394254195678106723315558779215561401994125303778838311407880890872087088961724022639117486401152016789021462009759793040925682948773505392949767932128977626467861096455868769491377154819727598934843730896703664565785600647039073291987101746664675843090091116626854548023206391297218403251346187916695985093905614355087684623426586102643950154510315352794408592840115851962414475061104910325221881691403088750558827749797816865409041129205063209943567211619774039857419195490848484973997648452714984751664255559604711146509847459025574316958345394852428269248750036887760740012492952790032581457735076377311468373175709849893500842706678599874955647533248869864258668255654822985208510086469078787214364019370445227313497004957141918733265727317027826287988601799702829815678059495984293790273969702541166453059271545584584251854204095306757561663312779869212518137616224640437173160871007151503505877646915227165463835466588716214054206917443531549288140170291407399308320516692321908456669117855090661861703742114100769844753914902955560473898498920263682828245440697973761666729337747419383508782510655937553006485894212728312764408461286370810579677273782498893554201657309869530013134521501881418608226722536589454582017810519778404218593004754731968677117657599428751952323422454695087650950822468732715897633904595366489480492732993661276522164)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [7847281165733071509520771637470435010827756343397945123328,25962742157029449979516414812234241,25963197756447100751516811624718869,921570136329438242433468261916099306944085352131808833627187749400,281811183622982011441178835392545432089,25963197755239946611986586878255646,289786876145964189709578563828674339359,25962603507745049944881226211435089,32453915510861569230414072198472278,28559851265248772509883690526351960,30994037522091017821628415673836121,233962301564954213651349200759338050138,353584464723875827563219691251489120859,244591987919674398055284683396248674909,265862394982954168886102676221156926046,200727545634010967032489831789606675040,121319354978374359577964099074269142554329829450338,233962301555033768375591555938642797155,29856964820278106541585164924265061,289786876145964189709578539635391996519,3397366348512505470222158094859314968568602636476264786265784555151994,22068687892321207279888501615796860,3942829226965860511807944409680821580115255285896928236176639536067185626429072000,253903155380969617552058105838779998849,112906711155229565046484294556570112137234322367119,30505982130228099583510535177151121,26936258217225494326579274665304746,718442427242973874025032159224261497031956593398817455,14571743546179406693233217771371177495932870251497380982492617175876267142003470476005,1128465245589449590860622746032873566993175355786339175,251787308693399508686817379562502014551384293899197616393203884940,5123010286257392351081295381430668209757274504693401901044652067857375,46298875430903097169038548116916658993203710120658297194196500711660033174926380972928270523049694600890702472174,877116000786094577570227342295774353402791643729399258909218710527]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 11055530712514798513354040872932402244565520403516743017115488975890664686565195655594911096573118674714677167003861087022348852026062373782261495378667269857430063100134598007766805915273562547128274684413569127156128861041950854066358934018802013870678709591169079743069843127170269433996642687068988685647321024185638326321440691692858913777101115787506129115756120031474392352147580350984024133034124296778997152110825391294013642210950819100743828772676256206920139914146754016390677838263657369005886140619275211364355395945557616870712391281396428044392655100101909133448511392524657624460312159649919729740457842891654121902651269155474971425738543001085859310457460875084539632957997740730875076582288782096526216265952105754250811669863845003207260251391152983746239290210637377569499568531486375311738934717147460789998999869233249675164843067604077363543337834221717628541018230276811002386106541166088323733303094930833315062016759173993086976697265548625489656388188247051223055037856133418313734298090042978606657932099365890547132011287137829738795673171088562144303597950657777197728039431050791484649403550207110028514450714123051459657092837295497936599987598598394366431078718139848600327065341546634822867802934303588993678386374363271929531754081187873480207260937499923430579517048104143079977917109557076926163663808006413627488020596635453548153137651562766849331977411778543718774320754201265537815897315294061943518766343967566447558972059978857282169639771504293654802337655019738445539793648588001845336854666871574100701668149937852740222686377974383871419540528351698089014080306241841335018144185461884336548674584941411990862693043851077712400779602812176354121593907781695097824077617200774347050032166314967977275136473771041314599722618212198606623724685541353721421990391337312871888292818219299935381111687791414787691138319208250911827490258404346651124513068181538432036502932741853706644980352812495089631915196622561598797809734248294158175946530162353594379053862204513972215011369605361402834243840800770167882870106711129265444708825032981793913586773129724182735483123027660561946159994975246347398631887553934014634733367374934087614628729507065500884885662014805819811944674598178298101158523000800170626158043441595108531774370863823544809022036620513453955746710704073927402317539062438546672854927634698681202884897001247330358352610445588714542157002708451202053757290505170468970113161157210558178820907858292775524173823977455840636416447597124470416598567586935189336510316829274374307803676643232660366375874884671777731390642296209645707939129978295161233060577044010330285704462371814156926723880880848466742576289723443373419067842830173538866678250488815092581059370326713404941883360818912034904015750574701394109646765728364597141267557540361126953056942535584338006938562939310458890041276197420111248533739546796129161569873764419341013912096982392698066471235687011072387244249094)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1022711431843390665747942081736115654029625173655813485403735793962767317705777974162671903883,2253086632105020769509466297073132543510250192712976872207146193483250502460347787589352432784,28559851256788653135966705682490516,233962301564954213651421278145123624090,2177973983284185192088931761632634967270555,2177973983284185192088931905767614252426396,5516518345920857878089835914400,204715715884220399208252957143729349796,289791501119667565757524826864502842533,35374374528327423139978554136732839,2285753308888575358544960387848363528182606198444237197478878323773864797237789805075522659499,2341300879343272075559443289185064362353842,993848156205877428237341806108847068824440280237319349,29856974740725743986936139547649206,4061287240513913109032163411624754499032486272290753055068257228904047934040188141,216848170610687381020993037844589470989632043963354343592088623933879728010877868088501486,4642603439225865014408605336594037897171191588262736111749442633949078528244650057453214353940980213803656433,3169277632975053031883506984182,25962603507745049926866827702445304,30506011840789042432707510090343673,760346602188487438786732814980018372122499135612396797,3644777174116057581337192178942,2734775780088269750016527436586084086378912946554972158720620335221788632387003651,1104537542210353857928270353755960419593585397139547397,281811183622982011441178769421579330822,69453588535388801864852781645061358175091329225275611741535841582553954845715647738161293803001062663,27720608465839125736982400350185466677860059594447877750621294092960933128,346278497435313939672508409063586047241,23773182456033116066365503449166288686353065227,333834934092806365968814384348887217755236602448539898748488272313725365626127,227088549849222255459707096029009549354577046072731337058737213986403509347602,1643332912029678093537122084878027135167694210394137876,34400779243598298606864944455755029,30506011840787714159045607016867094,271179793575574144163236001569347216663,227086782759503146324532587368986220736085356840109033309083882580746530202904,3723874771756197669667310642457,2221504870350317173363283424782690040947994,200602340649638467309850074452056441200032125429022,9833188877244659693401077386405765539122342698596989052191,9833188877244659693401077386514710307208554235933985514784,69453588535388801864763827990565759068107013093161037080679775510875676610144516578043828329143969057,5392407338395251170969196461509309876359808693603711438788635281335586,198944716358548860620688523580772409823900822479755933759025948507859591248096903891002659,658252848925201558956200739930335678177435638390804357833866880292,198944716358541622952503074133487945241126087681211857300906933762397126527551874978555173,24285243696111037958069222916685540190566926356792288919213811115392159390571487044902,3666970751697610119348607916712625509501301382618558227242853889746215,24285243696111037958069221711432955163106719558102015067928608844461980585941745018152,3644649025912854795834472441129,29857420399139886651762124353086763,3169272790188116745079097402668,30039824397906822097703796053709828174498869206766419666464144790061851949,44174600916133897592588638340647116438081639407523067002277862279639213358,44174600916133897592588638340647078319145790285598121803350891090057635119,30039824397906822097703796053709828169181389147794381069792567033222931760,30039824397906822097703796053709828174498869206766419666464144790598853937,44174600916133896807941940489349171027666199524795135302493004319469086002,658252848925201558956200739930335678246760280590785653228217836851,44174600916133897568143539301553510566114009009213230027275956933586593076,44174600916133897592681426887527254430253095652295999208895945019564238133,5392407338395251167986271887396668770277588979494025298495093437113654,5392407338395251170981619403881584800083871105356744322679000174961975,30039824397906822097703796053709828173834255208873961730012241259921679672,658252848925201558590825330597609948695839072411714898314234701113,44174600929299742248869725050494540342455975121111470060755174815343060282,44174600916133896783422012566647257608171954346359696190550732215274710331,198944716358541622952503064260661468569422208535839507218346549191297208100295543991313724,3666970751697610119348607916712625512260026031589421294543084512879933,33184131783868959159153752777827647,25962742157029449907472015451137344,5392407338395251170981619403881589453436541651952186348048968223040833,204715716399246984997026656185748170050,44174600916133897568143539301553510561460656338666634585250586965538514243,5392407338395251170970292766192270302630101342333977907879240673011012,30994037522090575153813840025560389,246086241467652686624389497271990912405494736541830509907674274120186344875334,25962742176372263093370275501614407,15421794641440764112956589882428231842711681966882229188828285336055575515248447726920,198944716358541622952503064260661468569420381569529973098998216849543885725019536846497098,289791419692917496797961727574533383499,28559851264042208053661078337365324,34059296543837480689492372910314366218871709957032930202451239118145998110523161847118,15421794626966090350165001330432655987786301032620460286008656299311265303805571900751,142244677984425215823666354387680896337,2003795266946496588842850656000175609652562,993848158881901505218739533760214541955515054213408083,33103031852387927499872723498968404,13351540581477099032034457245296735033416249426069961316225099860703629210946767508291495072474454,949371670946833490095603498344398070920368308943551824158106477881838719231021884910620386647,14352890439388888262042621909695339616664856870796568033617389897912388494752092545862417781237081,1227499331655177884730562113422221846117235187882487382053681883872703382628378029283783463859139124667739,5516497791230301218431796684125,50468710490155738069029123731688259494084975060752288991409705324072674654,1089025877970854542765307490289931182679391,21294430418506025786934206514259845258726553107556761010808160,12677760970163748110652309704244770722722909933247838627169,112496354532402129203304231190930091179697918961329848215577954,976597887204345871804140046521939545660942544736477613664862980607570517541931639526212341938965232133475,58750010629891417510096454245977253532441324010191344332110825287211623780,44174600929299742248869724319565266710101757219994255047453812597444846950,362233777773610000429938653224065443175,290412900628812792684975264970629252310260358198924687233691678310756331398507,370017642871357300481320609262542981915264309671541636779160104800487617242479,3031200814658707768296604985767716102925302125557348253897217478950415670896403826,362780637294025038267543594103179111509725138621755096754883055203601855456628,5513727098397429050045198029400898214391175843505144014953601527457141,1731606915225897279540327481254637259454909787097403313944913528365646491925260846573608772993,1307903432148324173596490764575636223544727008229637029899804707538530567975515679243851277745,719027515827610540390803839665503980489171630150833096043343171598557038901301869274511710002616383677918,10714332684991031095152259422257532981138900837123515306041502453759033653970445567308314300392959]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 14721505524448948394717542732417849821161954521729929170674774380600880871452376433604082939830236331165408968576012901698052311596225985587721355223525945033976316081136729825710771068001646896269800757303005057018912976056141936650126553784880207019808662227161581080464841211520167507301057570587659555795797790220640413241459566665199840806686573947990431871051856861780589618796312214108892846857860014981360137908348558940095195059013151738137445596042188968114097036391915364058972916028448153791802843143035091432949523117000304346636597877355891531420969739667858930156241393497550226366673725536034298809006324142939204735642458486307839435388532959035098367146166227497524214993096281200429319578049497607501063662702928634021982946668636192609148567001801031153918516524716581184631976728247879006167450809662180443091765881308980763881508213449673572957884407760497569104588628880279975221611037353173172609235959137850013457356511308181424095358451954056194289861021704817169436964635696416612358683087557812229222292558463046162439322765314840708914604640848981332535872779657900765531414521825934822293006699377905307412130133660197710194469274947720661219010081305517478543017004243311760520430393222945393467516436488778595598284116170783709338021176042565645611791850820714922157890989869165508464129320389943978847616689610615854051273494303392747054887960703667485538284333515936298673961090272501403011579431956132183757657234378244593880089295839853296360069290722518701451794913422626304976930777156388318254427674680288704683512111908246709621042606333486538196891191183372748728319769403972435954201027630214136548837342352363069745923144995068770058632136141384399291607981501347921535637546238618876735138284316580865612382155967770513148913448360425542890635060798349736075692785138774625020489525429344787250998216790922977053381025710870074908089983719748600096792677380223146807073163720307879258477673303874882553217144399706363409285539872519060850652886220633280010506332582640177785558820196355912858643890643575568403230642839193712918363886603150077093298515530769487183693573746884989235941714758541942958784802881692224109988359843236742631485669643715465656365539411751426827451228815683070811021648985678048271472156767890942633463395164405069583166121241475760137502918068397125961988135484599087509916745920732848587739395608577273442566263513198146491665602322570983691634756127913779652749212189799775151370437077248219615457786015821709701301913444108877431917615336067029268333524466002156435502086221530326756632191198804550757316920148559262408049116581525934985400118112506388020988129435557047402096010452480139182239993053976687639222512494150466953736924192231450046983518886811140192505322887541523117744144453643010877770442004069945325822657943473394222714532137891370515414586999566280103069384079267328826253723536905287439772093675508911546008006023305968987032715441631080679469123250251686028861205796581167566451630444824257396888289633877677013727402478193479414007417291845421989223113044446901324981730524748824198613647124836643686491597812907510033391971496153427220339289783360275063878550859300694582461673037950879624348522547021501373468720346014926719904628950165194711710749792822065182689948657062208884979059708570120047018946082071648840251667193640754238247142369)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [719027515827610540390803847081627654756260681321289122932143353379185279452281688633673726148718973429339,1307903432148324173596490872415421285062068473340860812552732119726360844468019634361619031745,29856964820279730287382827313309379,1307903432148324173596490683649719683712894654111590299719063447635887498903676705471729870729,1307903432148324173596490683661239019303844583786500850581613043661712433505707089506026497971,1307903432148324173596490683664530028418486995870810788946727744671677905236974249232723716031,26044921722151021775930833054902216,1307903432148324173596490683649719683590289021243233999677511157212497084707292270771497445326,10714344916159071630102451680458503647971647623112457206832213929090324824197589885700031142537212,4090993341366350077507742516270474671457142580357262358021673824440035517926909951]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 35804933628995791859022572283307787097873648785340504918221221319595931794397072127057737477489446836055165040842513855292545148166132893857894399402191409208253316547274314390271466522002021872080993521899477856515318118671293199945851163653846752709496166375813525898574942734985478256647162637036293615929683256374658658642075004461736258925686767607206106331175516117585858208063651656975917655136817486431601181274712638955820639759837343428322847303400368720629706474920795789508204210526929019760227598342301144312458029102978830075942070712486422656683292121119971184672121146481526358139151046301281614261829754166061570928971954418437858149029902637195674356768007514415899003177586316452561453329544844556398204699539508545833657410307826084177905667672793583507304018034348482554023587380561964055110871005315656915666864196107148099117583191258531458356279522356946065897242592608666617569561871147289993335726836286971408881396133637338143168275565201572811144746777816007763806055669660117057979283037624209714912716575888892039352788782317426865603580965226841601143943486354672714352696078771617265089039239043753954201717387110373326294702028500201321430941022718794667072118892625075874999632563971669474742382985008689136393004658939120186447682476253042455725738690799973389994063047253795182940514354809110132864796937884329921412143229610247793009978461975058978662534812150687540265232758769750412029825314437654099052752881462317896635521326998353841377584818104072266210042882364846658839566161529515024602446334165647796627259800025496802802780445840363560419345459748078198578897915654310060100403801371901635638726404772512725181685974550014266206897902606578616962893111427973350003255962407795055177726754720258394092958679861036224574468033720049273328633621764891685224946573284478983712158350901556897114194663706081093921946704442724540211463671852295001371306258320917534807178712786518833727672524092636359489343031674223748675777073650317979440037603640176206701921161272818299684786347996145175035144850128601707943555928311343370457013398415620789454907575072044443726097513947136998336392082447377654802710555898223578856683603259436378707171116596255383777137024851404367938890685120248059807581940464992196539642112547754327596190914851066645722193237410364306868002569096543258154864816488049468587192026028470101296147336661758395796241376596051342306406209892254598353886760675695317042440344205368249957237283419623206260155069531729665442383757782825107432291095496426447811953497695600549946406646037867907060045895379139066636923540587250671501109193965203043780740984116864870102151752963886686703081947404957864253648970761280098820370658154945750311554165147329076189043106661728563221332814159360161693902726095971727900773300016880963922201022563864)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1916619174420104947247400488944913374554239,253903155390880393487528398829653043328,203420625486236940400046495921118296837862172595666008152156366430209292409847519222704261,4991221952191677514330022413456239897871611349081438900468758243226929274569789237809999452416919963162486921,44284745763430790804119558434596132783231409050981869063743926731137263756,19489279868428769314236794504581116334518252396079924084984193618019723673097740593293,4660951428153785574277286267055170908120780890015621760650917728680973187941902023222863310913789343343683726,30039824397906822097703796053709828169181389137890860755509520434909653136,1726894294717940400263543340446402336690559630882513818860499977701689677694380177,271056403379354125015929684789632184239660736206938393214320202205476348300236821225547922,1731606915225897276824683529159270945455671277368073634125783590669929169090642871755626522783,568963797281905064874445413962576697088507744555234377229090053604484535726319798175533377509182585022626,29856905399157844589162622336018601,529502640778154729715908436468776506765533966087780904133014526647579308495005802641504146809562079318036657366739118,281811183622982011441178789212788631727,29939322512140481817058110910048449,384493641850307562550090536427809145577032542706884997861498485628537834744003,100895417901873186340034272199060368924268310578510359469703633432382840472455118199657628291892881604,27720554536072160631835421461926487240326844945990925893270103889634666693,100895417901873186340034272199060368924268310578510359469703633432382840472467208195957729110691784929,3722465171580686121815786694032044841328931784831573847707340517146661058737525304522429530877733637795882398032863537663]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 28290198852049813631174107908201592653261003819851836626491058231362589904522429031977458201269118143784329776413315777725172216793529629858966503613284680871332717113831803333247726848779171272180958971668206972133023717416465825464440564931236545853648887127243251945596414470788731783014115219754918702467557363066772797133407017085365000484749181507953674132586138425186106508887530505292617919955662078347032640567328824260656983960051707105458411388026768764573195632356596388540599099115017189914741807434782821358261590025805776603238618535778260283259573265487463946366696239253379891674569468417471097017000209746419346937388524653267640944342536990114149463666413825125798588301713947494560067642507655956932681157386118670938101030154199077070297298746988524281409218444543277049206256915534267077077351495922371049826772193023103709696922199185739547847336824998041180718524052601579866769405758758595716787827495602668613363613124097002965541199153501399442174957092946345708951360735831174993357060733912560243262425032595866000052708073857211096074612398713146147913322555948043504497950088159888591107360894612405043988976421948005528844386987217379193519288613943795085828186124035089543238093714123609701220768155243726641948059868792494637905786121443164104801204606332516356239601726307954794034169427017271426630387918418802822591732243719975962982248383061845461258099161951577180108347048722001328395429282557460112990626378747923922291854529451813687718675390645326381427673091953198478470205398630343512765231933583096339474844714724573583775958220471705610595914318786067503376604237508324469397936028200538219088138130077772264830922894224215540762472391007335576776979993191180691601971349838532952064820650192664201288494825319066016742766452550140193268559686231201092392421447618208766753763228115492159159928985695094113479171409355553934401976976684753613365046290519991032384224105061881273250897344216801684606147386674022571711208375560467686390174557280024793907616583555479492893041465345510833174003620254194876646900844891783327253984270330108600317349162944755025509727646509377491186468070608387293838886782588085053217944140694820250611319823223814879692287412310436347162700208839987658723295961389557696554612531749729234343641162159265885413588058993639575338286139279389701554603438082174851777922932295996145516575983277141174197306226050402689006360024596832505939901355589075245126569355375177099644226853850568979830982430738245645365148344026357028553956070717816188859892990655369552174973838094308010306297690227554765747298365582359121906224977837143948493176848218899711408533888174470062211469164963475490197767123683998593720700175829384030279874730892674857258075240308270054048606561486591506088135127619745257715328772946134701371492087696301049032160902248922698757388288192601918776)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [45397291991279981994939332929141661266258237134788739178497603632510738701855456289452925206951039359261926861328,12316335193099754191898714868049361440950721506165815364954056815476420956110243920856642199071345,658252848925201558956200739925682325447401429109623962971132144250,8478221256761328352606973260083447353370578560927800592188035445552250984470037526658621372476029,2743953286622787897270529320432285741906690262028362356897125886346280474748832156933026612098262163104082055656902863559,24285221447745979236244919709491505955183343475955016207583118223659602783849575361282,15421794626966090350118926399015340127099222738120805801597367333260851340383430486788,29856974723799454148540271345183511,4660951427333366291456928176124580385778350256931481434581176017482315171299028474884128469736783968552987579,13462183221194066286242171847730200170996240415365596883901,69453588535388801864556324946603600718811779571186397716409949677725033080919855401613714764660321214,413068853406495728885272229957139188918909221102867693530999172032,1268721552021795258222930967169247552646088,2562385146628653972102669421788281564614127126265567410130152814856599167825238358782643571054410905932084645405158124520,238302746639644282365068120628501315691231130008146676631664507470888693545986513296013784040910581987433441527886873638081768447]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 31253263809115783542418292983807150426033245825937594886280917850576437553813773446009083522719066548389956387771296209594057013123737527678829857959282859374846560720221886536131485811500162681176988337248349646203364247420703538963728761766531668946304055290309737397978631311051090403153205642218596263372787171638180005621020449457673822206197267086676144107324963172131520984507526988280194900338688843169621399175914621393763382042723093529476673806928099074785181952783998857273652820074392966354109590190680326706920711147268589123411144040301859445062905570033900469870049542843213870575263101057355574890282302339534506762923448829072614850958827050163838261781865227812511401537464795428447901126632472356180886137924440070187683795911467366902839055550218164731069309764597927649283819632313481585501640873375762527282322655984538898968973906836142725234085306167664007322676130301337968484077572419483965203728708719288726013932403998971519842350385024017989686523841213750259327323329873037803797438318814560231998870371014312379791725804149248944641399332165734729135701873629566308505534922888806190850265851962172745062620874197387004510982904270163559592500713908894442904113027694621297178532474322220147665293840796748769441602958067470424584998619942470258717710966813693411937982931311644223540277624786709004526187816195430474855532497369412968543006670959739149880242099644879589393759445024596662405130242576093813216073734925509535840012338900588002442460042910449916278553513036260571404183014706257631818624171644343909886006012798803569033498684706819344823913678643398476484544764476980168597955446258659377453653524154830590637343797325206373292754960279839751057823556616290045720279228679193393671250780506058288097430964053659469861144120849238630879053671291417847446353394759262513519530667565350479734413062898722351277430961225137363181071009271572161461491475181723747455127923620675767567191761353941267171016090392209506059472260744649162957361373455568360621359058784699252521974482999935070221071505912649530003059897361506406490767578809139783390202232719007299829117621568661274940866808561292686229124882729535840432232549912420896945544414248049966867533489458427235827433716565485268261394436142443360360550394652625314870814425990316887314864303166082869031330547456885675099239379972459122473350954834276942320661480043038578382512360472659171156717929952895526517199076724937315590007107343850306587446128224104437665534749236814854797682632918748027245604515490527997189869912775477321277778512279228011866516273538403979200786283194995833267448791312476474279607204230164918800423318905202895869691626593870863032023082801224727764915842707584576727296373387569634690930152149257664590893551530782010038230678999766184438934695665697918688332774575884763980096951355547917656452694773154941165527108765)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [69453588535388801864556324946603600718811779571186397716409949689023471045091640321296074777043250320,8478221256761328352606973260083447356182818230077040484694925653438814829212836751741797519174857,82850599422416819590888692841645301825050432186348061854132327277548919691293041801429858118810053893,1022707950398618002007732285911949903881719463341012151106310264094720695755000894438746893578,2562385145426090075063375745334081438298019493447947959216946364514876316033414197102726128246215790473056746888975461692,1034939118256998089917953897422010849154220254902466811591990131427962445815572994621396069750,7780116269235604472448779407975519976136970428842574070429878547535258283369485818869709765159384098602593702,8378023528173265751615841869091577980211542434842180632469888137522737502484822929625794117905838,425749258910479384903145053117364499753413944436900600903603004830108511465220483222037439783907430160440911453780101906140218019370249795449749288597433838,568963797548927890291341396453970998917608879236836710897218843963389119767041042069999353245119688060401,671125545383413911548127663877215583048696447447460105769215909836524749897867540539898133760914733618379671757499901,4660951427333366291474336068069365962955463285366907574923081378057362964005593486725138975438171270532935167]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 546834975908862507258076666391808219972623425292540257610003282084916410779442270440730629578676405218128370976427927318919244652568856964209410497904078505088534919764033036307032127105548471907336346447924157566802981650281637462444863786837821246935172315959391952715909644275555342865015531984004151126123008085253436449092046834085133094366548995528952549452921469116909215253090839973761610967819702611556415570900832697533051660700515947073217613962364694057525081440023903803565935516820470383981561759369624938083997266412780851623601580620583285504376053897981784477555715506313305908542088677509401262293958216857044501141428905622347603313163294195021151339673966766499996189803621185858389860952196729396861136605951518859721084803858137658163797307222345805862801910548945988839339374032869444800674556918084181291011292918605867284757890016528631550239223726569990956871146998442080498521987965921045060380895631649218892630825745000933020354787246212117155937622640812273153907359833429775103871596117904475746058884923180634498322589309799207949522754372489166214477453122097702868771607702573691328948636460103191107695816351226399528440949321957652812026482322963530032847327020757785067288424981208501314282913148827614152604910742658279421296543410841205580417107891093474801426569425464705723492775597196978263701086581084027460865508630673417147703995652277670915374812263575196863635363655508609106345287139493990619557923785604585857024099843204420400405759624487014292152757730383241481745590479574557284465813545613437776304580027620993012377910008601159626352566414509999578107840483368446332860709121920115717894561637895594459121402529922774793491928628325310082719883243820786167464849761815795138212380250439186945052274310746674638121502440635913011887761032070444030154452226605809170570396109277955189164180340203694615994826694587952114987214874013397884039206478876072562229932070150122929017688338510677838853278612475416662441021481023496349006497094793160210425863481112242156182037595475320362022250273649320276919421460103171255544951075501192998358746944580556980661247968950952186426017003971906118870850046409429444002895762405326408462258923393853357601957273534656183504250028792703487157440476857196979107891020028526906586633587656328169800843903119939843237841849555410830098550414158364175495167022387253197686930054027848550707892106793243903263247036778193243024167124188529096014470427384706048040640222642577127896837556471084429696505583315776594504292193310315606728810708949413439670894912078131334082679156016894336283597070212032787700031248776243130391531115399733150468177446480428155264302219661962001961015359665703862551134525666221461847199808199082775192010420200800477145621090521471784968449057956812306391957123794952728009823939567229946156008274382722585371188)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1034939118256998089917843415537530194846535428476201231041860635962016437420720888265448730312,69453588535388801864556324946603600718811980536527625899634623259835537768834481804686969862963179209,69453588535388801864556324946603600718811980536527625899634623258505985254495907505056379646662258378,8478221256761328352606973260083447353370603092837844958451492097147853176338405349771884089159371,227088108110496114196474060409967348537928458528119973731457111103749575945933,28383364834757689915198372501151916439300526173160707619106306291754348238,3383873211142471580676487347562344694427744202378069431386325961158351,69453588535388801864556324946603600718811779571162447358015832061420442295605579436679388312931249872,69453588535388801864556324946603600718811980536527625899634623258505904124857492898374683857657114321,69453588535388801864556324946603600718811779620232236219256812420652034032007681847730472971722141394,69453588535388801864556324946603600718811779571186392600841861574832291388676640503319017127577497299,69453588535388801864556324946603600718811980536527633939097906934140610770060369991506461917339299540,69453588535388801864556324946603600718811779571186392600841861574831723481207738256637222995135409877,69453588535388801864556324946603600718811779571162447358015832061420442295605579436589296528906104534,568963797281905064876874039136528585909172205852201982836885184601618746339853329300064681967047831301848,69453588535388801864556324946603600718811779620232244257605020721412206644840404660377674525375049433,1166976464263171382502291984501106072502096115838823573125965541713136325451547427199797652013697770565338,562239915147593712550863409488370563025206055704407890153540800420764952460528160741238709434871113330395,145734057759924930789670567854971606914008283911821206376344079302663466359626876677303638542319202012,568963797281905064874445413962576697088506098246693052535559403880429851640919279832207125632790319705822,69453588535388801864556324946603600718811980536527625899634623257841371325931719284058493534855081695,3383856754891621164889113458162346821207097324377885053324788659138272,1034939118256998089917843415537530194503244453239238151903849634477992476280737932897257893601,55319333970555745506534807961669050308154055607404345721505345735072629014749497908199525497302335082954317999842,38182514092714936659570334361038260654481751710403023989347133228769454442553591401331737234349659683641394048739,8478221256761328352606973260083447353370603092837844958451492096985504767826363439000513341927140,8478221256761328352606973260083447353370578566922881379102175381031753601721004606850933196959461,8478221256761328352606973260083447353370603092837844958451492096985593901927781639487700886204134,1034939118256998089917843415537530194503244453239238151903849634458187854241824955893679238887,69453588535388801864556324946603600718811980536527633939097906934141178647812664747743628450085318376,100622011561275309849487709420670666253599164399648704991745724027878570648443330261744907957175430889,8478221256761328352606973260083447353370578560932915937121674399888456447527417607820863160299242,69453588535388801864556324946603600718811779571186397716186795213786627663466758673124658549117529837,8478221256761328352606973260083447353370578560935838940396336206211730779363318811414701793193710,1034939118256998089917843415537530194503244453238881339980673144507737576932946354283017776880,69453588535388801864556324946603600718811779571162447358015832061420442295605579436589311922337328881,8478221256761328352606973260083447353370578560927800592188035445471180769595906196323422332628722,69453588535388801864556324946603600718811779620232236219256812420652034032007681847640396581128220403,8478221256761328352606973260083447353370578560935838940396336205724863817192850173860175025385204,100622011561275309849487709420670666253599164399648704991522705686857522946997142250940894741507714805,69453588535388801864556324946603600718811779571186392599726786201286823092814572882464932494412197622,69453588535388801864556324946603600718811779620232244257605156839012003251446889539693479854205939447,3383860047106013011028150107808884235623704340491144362747419172286200,8478221256761328352606973260083447353370578560935838940532453805521450616637100923581105470287609,69453588535388801864556324946603600718811779571186397716186795213786627564423090392955551769669250810,8478221256761328352606973260083447353370578560935838940396336204994677258374951692743421714345723,1034939118256998089917843415537530194503244453238256908226078545589734073848663890783818067708,8478221256761328352606973260083447353370578566922881022290252204541793238251236874411953486933757,69453588535388801864556324946603600718811779620232244257605020721411557578016481054295211361876160254,6752628889272052435247131161183306530402175834209666787253554373462855422833989449335294468425167031494618879,8478221256761328352606973260083447353370578566922881379102175381031753599302414863651754364481280,43962784309696957920377423704046343592121969591405031151016681174021355409335076015393573960216524961581788084118984769777409,69453588535388801864556324946603600718811779571186392600841861574831885730581047155717572373952704258,4660951427333366291471352067898049245921817237376521194501327017531172272878997691540424015217245375103610627,30841766028760295948895422274651650378703086644025267575919216962529585543744396209924,8478221256761328352606973260083447353370578560935838940396336205643793603527644663139605160242949,8478221256761328352606973260083447353370578560935838940396336205968262635956984501989741233811206,2562385145426090075055719867069443533058166866015977079486435716563796089202544267662981145797302046320148234022726774535,77713237930247927210698585443396764990109133220235328607902544177235611121365835811204638996340650242145603661576,6752628889272052435247131161183306530402175834209666787253554373462953424155662679612771920222015596714372873,8478221256761328352606973260083447353370578560927800592188035445552310408010512878019211337772810,1146888206894280741284817161773331116630299181482711834545600121278894527868535075434279371403096239648523,69453588535388801864556324946603600718811779620232244257605020721411963255925160840332587158359617292,100622011561275309849487709420670666253599164399648704991745724027878570737577431679945395144719707918,1034939118256998089917843415537530194503244453239238206366973487777759190090688834237127307023,8478221256761328352606973260083447353370603092837845404613402702811535585718323841561716072754960,8478221256761328352606973260083447353370578560927800592188035445876769538128464253441777393053457,9761699073451026258480528175819644596727269099998451621609244283036245019968063614962148605441353693916147474,8478221256761328352606973260083447353370603092837844958451492096904385032932071040346923529776915,69453588535388801864556324946603600718811779571162447358015832061420036617702945460421782770326548244,8478221256761328352606973260083447353370578566922881022290252204541783334730922591369754293939989,69453588535388801864556324946603600718811980536527625900749698633380681546142890998850304535173377814,69453588535388801864556324946603600718811779571186397716409949675730785369701587104371967330885938967,285799435537612702230394084892914167579,362780637294025038267543594103179111509723144049574865400059178531882827951900,69453588535388801864556324946603600718811779571186397716186795213786059686670795636718385236923232033,5541661620029294677116617789201862947541288712742766012976245396635682497724441178044446935331909633780592419,3231289544860830620244041575587820453347744295900855344429508701829235629589016357,362782625118315715636626266234979562031808774739902911784605444558708798664500,59181496970918813249333,109644420801012694675346410473127740752797106325667393476838155109620668936751362923542536305602834270,38182514092714936659570334361038260666242327539293536354703301078871994962195191812074112320387016204438823087987,1633829188361841947399441616349382018829637761034024036049941422594890061063137861412231163807,199442039594951409594658420180132672382007519792920453435205212573958502478642747753476009,568963797281905064874445413962576697088506098247158970092830307852480274801390721139573007387349978558426,13384328711060209233096225721134137498252073767344507214583447281799736889990104344515455884570602,18217804213790344420280064380660753921793056818566032103700307457885522173874062124461106991467642676636156213949399193612448592870617087]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 644495673294227040709000555555238501089557913743115683306787569950532050307928091865189699835632911617939533797585913797176255221374000734212890084205112317399224223951085755444392550998188004364180913283006669541885182797126498897705764965227051033081456643690254195438883216275477760604292469236300086745980563728976713511883878811694028258727337078189771321530891825086283162943111725321365658981494051085108013540637775758651079660377614588353353894726445001348689722965810650651309976290355773585363460499113762047393501169305172618004318524401370250717214469837310312886402677513761634117174061056025658653991306750291572635935671355984407322085179572166235969880024277848779050488046649467645938849195675830685990369750053922285352711631553459582890642623282989537050162977344940486718964262349430919143517943678533275848011927387261366998916006324669666086028597637556465325171345431215382555778570690456850981847702294530370826443043262023778715890891142656457273880515374708918452206708449110417294225859770315537719900804092497719480156574453238439308164822731629911894425342467060544598875152804649468976590263095491493612860985903790019829610558802984942386911682226688914740969598225279969159031869447310672304740989447202460672876373697303590468734936721275120954259373905286904284598651268465897630037743917772970399996573304892398965286817036577636223730005192615935858910755592881542710314516290357671133532383819097296466911902968898691189866595092934112380987953206284071005837427563485472148351089298507988743221866519954357865433497107331750051081330085534275372638254800147939369241119697875403431837844275418203610906440492090587290386902795531264287424209720701827993253903588580130307345644883187943055578795531833363323966798489691729590756323722660680043362959663872908518489205011113464639482066697140384846066377122644106518927207628963277602325015979744426140560952487496718245362264606776905114474854386821262593199609493598608110016882086285849441635024277901255893258649072109450583348679068405732465856272792652021572061896167844593701438315969365323312256166869436649889190336103376910173653456548023824358358273306096821555378100434446887294598677541894083934223482861736736689547586863268894166799394170526114274185875598692533537847910625464720619642623620959523174811911673808887712872842196553492843648484423981699573490573021583315385788246375591003281374161655254411681101579560291708335742702983484484436050250487230691556388863481178402989961010308150654308417749233367991109642806120041422393191020940444857034468540906340231722390085316065963443055242120294855247913964250302280865381089189749607001357482982577275899028441120719090079815086390665449612345875325037104735987232013657577671674236830986329383942322694492646102012201223760086132657935869315296687369199970850811194581530206220496968269918485986649790449504203788513059049240811376935954817469541027416711027477968878625123814559723304405475869808486324834365571990949340244538656998201680396117365205298854946742385641294840913869961222331396209762728973669697696382665392497280963070221291150141856475247793701937881941908480612682561569703997)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [9048524186843715864454692254182913133136835136427309477966,8478221256761328352606973260083447353370578560935838940532453805521480327198043844785088564932689,271056403379354125015929697954472234458020967008680823412152647487759133851188490778456344,24345952098993091991535449271639913601124269493710272888113724642366984386110761840957,42724292889443340654099064785679511675863287263547229057954646175399547365172065924637736473548656032516855002212175360143678,568963797281905064874445413962576697088506098648942479108151807349985451447749945419506926355000345080264,16575276530090175707857601644345837974554642137501714803106475003411367245289927848395,1034939118256998089921487591551566412560747947474085782642860530483164491154607790885517242859,938657042918968262724587855063995252084019826707255007278379253756565107450427457957795924586356193576431002233948324910637336694612325043825210107810132472,55319333970555745506534807961669050308154055607404345721505345735072629014744180428110840479468507354558990758393,3712296990905378618391499009933415194780233592607088153756533968783671811058823446482011813308879706086394545764290376191]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 17022378723313215889607565200803472515316596441884583227806272857765874202866265189438859849004910590416545389928083548676021266313784195708405703604277170182857931929431949251614730319373774084936140400188366390793066546094091615564958431562029311881814639104332018397911995589510079051697545061803552977313787522503046569896872232009346706717985653820697210190030187825037525288058888809906333462011672661124376074471661390467529465691331980388826769021991544843074964812377997171850128941399674619180608899076356016914593373806892797069728523020247722839984891862449949216517200084072619808443955962538957598397874465105612093268430878549378959049423474779123246234917220382969437947464612172160290702096962923601177526288704474211706430603882473865227700631059117861766225735569642510031820825609105035362716810909228888997546536761636273285531985392190611419639975566996383101011895638135271168854479185052564884406673279968180905051114067102967350124685845769688880452707309114516452896945247468847676209017556985361504234600939321839952574479772162649406839465808884350025842928215167907413151019791419713935001055520688896521762633342852122805751923680842878018008021752524570858370263430376071670538548122413680567767436660300021531208173785689815717073918156438996991628464306550362645669259737115953003918452142005773539778547645605059174193398789247546864821060377968750838756242880340837053441640964860224201287418761929222304964139201531415103932459050452547374614659954364228713268954294827339458060022882738382802452157789635177002453845536967047250392528398692597518612784014133152904389828518511114414501986074565180366404501462708186196638724121748955796223857815195956391384288905573224970076372761987627677762468916817589068449749581487569633871775068105952124958178339739175291404494281721354542597717370954268815225967522296592649860916583910492072956519897625905884706897265214229296442872595441927165228665467989472871231855529080812669092230018555062804418258010338723804715282306536794845152452131986327905698652853460621448927456914592766160613598600699208566103998706718836424338693237522275044438253796797872943663444726285786070053587690956033856728283711994203679724126733217501476421446407309619789373247003056377310707915023632099925031927718704502059924593573899011370678273968524812670811928138302222592416010680528456227616084402977321656843919904802131694277717871032653408522500652464012298839663699913087148247556383744038651180102180895653783878397871456836244677964206113372774358471765034517551633856428507581100269121759419827891738952178875725656439801735311125281596234346000136482047662284768326030286263330125356250815664693795877528796476464718039173796207082034352879188385299926644417182935330734625869113673445813959741852151543974416721693590916126921014027738685910900309075737779002744455030808511026719607459671610496)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [126335341584106212148619090765572071845794427181895237139021060849995665424135461315654163,69453588535388801864815702846544063243683439270100141860628376114132427699084572576962061008728338965,568963797281905064874445413962576697263752334405385433653268896641514776783023990414222530724779884917271,568963797281905064874445413962576697263752334405385433656192212219168160098371707297063171298168896860696,69453588567984361607829718692233238734535661078183493649983757011561110607719533006976429271592055322,8478221256761328352638635601384773345176201055835670988463615488987163473989773881234520226771483,568963797281905064876509736820860015264381177266671841756844910635983063768000090128280848063085269856796,291111202706453292443985596154408155441802202119584104541217750767520231733069702719815962975895383295045670419347115583517864478,69453588535388801864808293962526102434424407271452469884321676312042565525606757101202783438471541279,69453588535388801864808317483015138582077780428060525731153132836127724140062203894748542190596764192,8478221256761328352637731196597424612572812769883419245263654014024195611576625275488971031425569,69453588535388801864815733604259599991752446867375084707045823699623420835880904906565472367499391522,568963797281905064874445413962576697263752334405385433655826836809835434368820786088884100538855793472035,8478221256761328352637730975687606812399454428467378086959336052599988918903848988646907341550116,568963797548927890291341307495790062048327855359663282728829344795334611479203355600322619834186906841637,8478221256761328352632303221504607615738974511605235981821535227555687467217034088856847583916582,69453588535388801864815733604259599999980371707251252165494437641469440298709524978179554796640514600,568963797281905064876509736820860015264372949341831965589386462022041217748537261508209233980656128733737,4660951427333366291468863569547997972865878633489705606804986647547782856482625904893348729507535901870371370,312791155447520761115200179085625431377857147312374514550320021842376355938387639028424238115717203434935435858653739,568963797281905064874445413962576697263752334405385433653268896636070258912288974998808500968278213112365,8478221256761328352638635601384765117251361173680440153168316424798529741756929955329950127075886,20991059111330980870190554156774439083156972953372544109924208553431857882842698690874277577539265728224271911091426478371375,38182514092714936659570334361038260666242327552780092108193391973590749136464971823604534391516185847468629537329,568963797281905064874445413962576697088507744555234311378941531204657202249931318403769534915017460265522,4660951427333366291468863569547997972865878633490107341316051395116668333048817239802362614657901284332515891,2562385146478347246805143861555319866359036495149886624946126774573626088428944292832596188068866541098787055421240750761,233962301564917944548451073385712038571,568963797281905064876570252543895885108867817264183916055937958472124190060188525235089066980907870696116,8478221256761328352608782953378269535618501087775919128727102300330970802621328819329734918910662,8478221256761328352606973260083447353370578560935839564964208400120368610468040635264828245652167,8478221256761328352606973260083447353370578566922881022290252204541852659373122572665148644897525,69453588535388801864556324946603600740204142383469901570117669803206860049294055914851074603493733113,568963797281905064874445413962576697263752334606350840745852381302872759298611061056286575235010887004927,62723271833071047160578,25802953768162388754258804457772835276360381802440786870158615650567970923697145131780,70000501414317121858436652047726062607965073249400769831461371583356683456834442933072444799001408261,271179956122050645967460099148338705160,568963797548927890291341255634504573521520486616584910585401809235893815609808938087612134982583872238368,4660951427333366291468367703313257356072693121692941829474334162729555380216213164394865960478070277908050725,69453588535388801864808293962526102426196482333496587810456175435262336325158349277989397189579879207,1034939119228377002912484414856843707065958894710309999185201195664466908845594754763542606784,69453588535388801864756424534522877595872686561065763430167866968596823963455579226115378967272862662,281811183563557262187635827373723890631,1860303971285429534164135914616329029881474627152679943247873737011298551599477708,69453588535388801864756417296854489948467085859487847021696312789658124230771873753255275737412383720,69453588535388801864756417296854489948467085859487847021696312789658124230773082679074890366587089919]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 111517298716351513515486251223748018088789930504794958505806769663602934992081137822773989366151344816671030403423938440885109536053176341696041922539279553713989259378248196956786268334994104077585056071960307282563524570254343047005910907579974007856675470993856830217565515006407341966378330540709989648528136011489612281993059087515682365868698948560312340782660580013941345260292799996217554618376950713473714952856908368679530065847573887861416647082565969354642151540745299520029910734906371273613229721473074687837310536242604752802336237399700610167045538474103552198859812655517825922058277608273533462615929898254960633053447273878067038366419843864664369867488329427645629426038704203969426766922475500250004919368581456369886818718214390757914166756926548283027410353428526975193762412085396246923981342924153312264287828891248233417818886743440824574073900646826478091153549355376873424156161290306523240337966736766064596180961542838379628628916504930763828208771609356015772040732529744719195955139246795286987308195179128330210265405760324425929349617568931798102890659768741579583447857540115759420545470424770667498461612251287564868619366189271382962829528404868465728948339145706670325295774530618906319111472905358895422444669654013703289739465374503615228634776284157840930703969019525285535804988908595951520173834074425034671660930393796115621438572590076326628851643599998865387896238844722392319093073463167798907129320632464667351942068970321903195290170454413761867083834640225060851967897221732988484941939734613983742598394169416471840862167859967237095143585054446142469002623716149831165811759339421547776588633360751720987585213458996518022145565338291576134317083261847925851603814285409637551850743903101927209988707702561401763476307614635317637747486847187949679867042064432229828809908729766963672435955193364888100842017855953511985142998032950920682496972225040911071178789983468329714079371545691662999072781569256182165449552833581530995331437925959160713759015294326445362118714805599661021256460750420341067751780864359339841985304992298979101816589538768889388010825492700477878460165419257174777791887810774562660761167715575964044890619392523698450039305194242179809037243800275366875399175133977309928561039772339998880845781814410728618342570283286658593094635557112541255497655526385217467280898379206921464999607583637611966199511608793806402077548517814297003702995673790106266131598434851536469306406146564805272124830874290470847517283771180026198007226624662721068179000710086471714825390752952276410202000277993819254575897885696073350640903286289311572105183836133961416589666753542107155196719923554694117251434663098354481266416411986114963437028263012785424271125411222663584812273464026569675152047211714798729490464799054499535034088982550918517024529036466662042864287347628457775634255453913856134958753669007364464954397896213137551188809252527493129105377018450908607308734108767906969748236960187977390845125056309368584424126694658471235611272118537685544923667891892)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [568963797382053903110020303666694376341395149204226242741346145889663729484855833530151146871061420815679,8478221260740278516580776207548002775211872675240707555752860749412229581615832273656333346125138,8478221256761328352606973260164330488800641607178699224293712706637540356557708367188772683625811,8478221256761328352643158729870597781135217014925611340409680222766226548264143115077704833152343,126335341584106212148174245060733666363104661727295020429497854919442663152951503815292271,6752628889272052435247131161183306530402175834209666787253554373462953424155662590481089091674635803977430393,126335341584106212148174245060733666363104661727295020429497854919442663152951503815292282,1034939118256998089921818875376212359622586721392100805487926361397460325134276242274382886271,69453588535388801864571149954074851438948857202627253837670497083357919703787836730213681520145708417,126335341584106212148268611458899113528463755985763981939776930801656762255420806729414021,233962301555043439781986336797243520390,69453588535388801864556324946603600718811980536527633939097906934140205092151689762747228351826605447,69453588535388801864623024810053101691336520712347223610550439526516762297624018005418332190213780874,3031200814658748234552110913492807748577293764392794991710919766017121821165630862,1022707950398618002007732285911949903881710482778067833254026362862885007469053738917672793488,15421794634203758535624322044073768751853662447940733607371746743690139556010231182748,69453588535388801864571149954074784035787765345429687378231003637709721326669415726015334282948621725,15421794634203758535624322044073768751853662447940733607371746743690139556010231182750,15421794626966090350118926399015340129291653621872772833327262316164098614415010674080,244598073593291026909124502534167770529,3644632099623214617723770680739,8478221256761328352638635601384765117251361173680440153168333040716582598559535909480166938752420,14552446621329456934406007633867216187686629499194827700805887271196402332576319168730223429662118,210802526210684438110106860095100763970124598798673504837637557565403305883049,285799435537611493009426565084386637226,38182514092714936659570334361038260666242327552780092108193362041305707512010209842327037190455983943549274142123,55318416571109349477930163633371667531699616680601492360911117157282731834990820325694585343974463132919794873772,312791155447527481171348007869339571642234518429227830617490538254827272253721666816139021072694735131510132602680749,562239641641120573724169280924308894328451251430982256591371670342046125744310287729515079223582374770094,573235760350127870518268885117574329959573517108063642823827619209634361214444065136895324282009823458472975447021290797836724892952991251283704814134998447,568963797281905064876570259954589596297104324774461467676711629966892402518479489475052288125986096133552,8478221256761328352606973260083447353370578566922880397858497609942934665542182860981425869534641,8478221264221541171449283696541087152956121116992458204122655494236946395030213671490919656961459,14151949052094286293956937751230028370039953909271480742112346012955598189926423313684902317241780,126335341584106212148767436293227505520031780204456854648830937785302948132908455671477685,15421794641440764112956584258046955314896656688770107648974281996156238556504801785270,1034939118256998089921818875376212359622544815755475079864578508301731149590369841318583186872,15421794626966090350118926399015340129291653621872772833327262316164098614415010674105,126335341584106212148524770445150232622583102589166757055160123761726232843300709601490362,15421794626966532102408962532059384276623075342296881130282102038854275354740499002811,15421794626966311246525865234018186364435482477482402694794992586484510153965337425340,7486548446388875318962596276127273561763436281797459037331511650622157451607056916572005162417720882716849597,69453588535388801864852787977441238357276213955696408804108153494221251063651558356280771206946338238,8478221256761328352608782953378277763543561655275346250538841091148475012562392170912300509803968,8477339848496753110411576577795078068662534199698523222510803462581239691650586412467506931536498730603754945,913885308397079506709301318059580216689806829507981165415419535897790853877157566519564378288773035832770,69453588535388801864815702846543995840523150832881854434156969954646760648578597547175308570927412675,7486548446388875318962596397544081135122897547329381707098084076521145099709287395444093887623988831685031364,1034939118256998089922260910668351791932586161723604127497221106853729945921880159539534345669,1034939118256998089917843415545758119563811952665378616520359615130940143308640898273419310534,1034939118256998089921818875376212359622586721392100805487926199138183495920912850696372598215,14117814982353881293136514077210056,126335341584106212148174245060733666321196832670800002589127201994202914416482492434462153,17200751131121402225923731735721418,20121418122510461446139063028954571,69453588535388801864630442741432677575250636076737403441122495735712162711073905597461409109689611725,568963797281905064876873861261787003448148924264388869555379740946462964101961931845843924085107664729551,69453588535388801864815702846544063243683439098445674045202381557238200140634224209738568095007618512,8367251914929062779421151682226353811645392802271964048290918365530446682729643611540009246536144218000307666,69453588535388801864571149954074784035788568937063434226625085480766480211732210067650421996065502676,312791155575970122901018444069933820067024517159411571429753662742043492377009334534144408954926758167204625121392086,15421794641440764112956584258046955314896656688770107648974281996156238556504801785303,1034939118256998089917843415537530194503244453238256908228737569587808010984181888208448107992,15421794641440764112956584258046955314896656688770107648974281996156238556504801785305,116206172975354269810641819451225019807732302217293664220346571351136000851568980161189168880380130778,126335341584106212148174245060733666321196832670756437805935960353682608546897967265723867,1164689546553365406757002611934710011869083210463452700521580361209523259402947834747091791790704096498334169615588700427027897039312068473370111]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2651440557058127580192259816391903184194031907458655804845557033369810313618453186390083001786423689830693395684290954250479993252142243786576540016409403248878435067826441054814823639906195844312654703734373405455643951841681719092775267868319133503546085361291204333399682772749553145198818364828699025642666944749145903039488221747952266799024591189530553752532048722720327748282315240758050395227533730747507269692443384137992699464206519896645328825178862453393689066277961384626385567742746466118209638181004752783407683496229966121744530592470658809003901611415785825850313364101024272989201965775984135052988254805140206376567032416479244912357066172901288498863812141534110121578295083172785900735327741922547374134629445756607005973945837638110243338272634029512912391046308740140335078933647507501919868146169089416935695199949581147484060425179965308798424153643725075667602365562530614053571364912228539705630237377488795958059903828914385275375325954787320028610282055016994094988327065411093988865182421190923551822055208047895688861897315530479768436739282095895536460749204770257482157523057277546877233493670772632904810348571707334856858174157429587393373222416923657550772473578540546868519767301971063334969283486310228782782415295261253936105206904401146523861893103622948341665541567764943678116850455877296905971468349070053265042743198869477066403477487340797178821078855496448380234475493424847258465263440661596575516258078037910060779289425894637692794226788315210119522962738994968772866382114257679498959462362932318919373258057535451247016272898008621938159184304941890412457095669048874533368132849066237814218673732685185262269446311112719425409845183100748105953707154003503457766982209551475180894651890067984819647580248841217031578900414985276219895461921578088826301930278474354536540489181814709711938981383074252919743000662149665514225288223661214169635772760933448369023443977312289833117859265112540213593569972290169176932191982431934948168021387209045121189651289718663277163060092546672203849159768810304765896233381019238712455728678658669684361567544381454981108111315129728211215394251516297992505326458618012765494844862533035579208788730308935122981302990191182588410432761571377877261601249729340608048237861490418758726216577054211460068395082157171861340479049570261480156081393284152374144825886760829241169067254999603833525351782405302279171592224967609669116639562837231250213773676847038183717594258439545936237974408758005708166153998386688120887023379639606331420220501904224759504758820618711578641620111194223741586114132619867988818186945521213104597813569587414572535048617622166563664808884044173995640260276013130034522372917464532387519686806637767547529971928847563199451686807010852104631354833544407262341850637184572604486878198355101652187435220439070780422759101981573775050929570962319682188121598832349884842067241515457889704111872299144773408076987884973318701951093875792894260038966836142321100400173442674897661736303530140741633704409144511410458744483251978024480057084636333314039993448845074333749153)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [824295518709967338287003322988447857944564822634719048621788834462089047443194792271421633745323229820465,568963797281905064874445413962576697209840669397437933783850390083667721597090145926930275956513338144369,126335341584106212148295571405566264168263538435009415343318725033484302862289831442101945,568963797382053903110020303666694376368378133337232649557851004313268222332500651195554035653364309669621,36602664190497865643767,183527696029838237045686183302920733535174796502497778805058850365169801673502089690593026,175570524247281650771200067332571600093567498089740215326011426734879249721301555682064131,214361736687245008859319882688023625621403077851933337286367616932545690488279158973642500,230276080252358181408292114628721892504617674677448464244462464193126794392680226990700293,1034939118256998089918837334440957000061660884145241222147052285388471304756655258328321079046,126335341584106212148295571405566264168258423000851001572397748608388098824886420085257991,1034939119167668600030430138737925677851089003539118433134398481856002855972621680323095279368,8478221256761328352615115333258435265055727626018948194647270450014253207740297138429074153256716,63734712477578071838300414338530738908262673777547697616159461547654649298530445971171909371632629525673370826530,15421794626966090350118926399015340127099222738129447974119724082386547083574356588449,126335341584106212148174245060733666321196832760019322253773882746255521103460904453912516,8478221256761328352606973260083447353370578566922881379178416576367993415587884579404298926012374,126335341584106212148174245060733666321196832760019308295257334236346721979570991407413217,568963797281905064874445413962576697088506098648942544963417012913287894068380106779623789333136470554623]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 6636169549585463118104693060573154971146294599232630537707000127181601785702303390005490947092184161879337059898957137841589490613968670532671509686606017000030066175814478016798530009690013957975821246196079025443332910372104024343600165720363620174302924401671184384396380257933636244298632807062665781028659742948284524616277979962192369749686368496867533228075242202250176079264869712075592708331252445982156212543936991956219295570831435595801762788833127966783260438150271404132466823455573250116028301873973352438112300730572995764241378844805557254822498159990680619624517205097965934564904495713878565010536221828123667173942713995470413893111217661244964411837580155899344605839278859723122151312933323890532272480992297484900547529981734520302897134802624197131193445850710889168473030746905113198495254938335104297781942735147708785503710799417778776455270560499797339905801402467230372119056078425886833960276183372693511903197088475446203326725560384229272897143577924772482123930227091737316883717740625133336766213914000663544235861649730570885923912549453885300187062196055612738802139610977847474422777370141306594040025939377446456619949670809694416761956782011279733123343226262771993252680987409821170482433275920004800264360806085479447150538293202279822638444778090636541354487498388725061225605639969773294593801203249165867706732502447150741935488085407644114640596340864195662673332389086526219278731814209445597218094451916225268387990609394639403600877372857307528782483521752743324765566876196718928683932023468677751730448490443769476342288686154963984833273096530680337625139802961346447566394012297985730885786476051207361750482480609870814862759671098734924003898339855919386276295162885746114898557865787316795030197582369926108001597290838356229588016537702110542407444671565068659383700079553787042994830114765817055235889445470432314592493583606766443091943614540129696309139680766153891490114868870327643744797080579642988720104702027239801898065587049764947540435816020400753442662271698379141771925595618081133405881992910756271029871819456519334813741175376131231749221704598592614392399930119534521176700485544286969430996933050216701768960182857799074787533115587351017588189018327710909270807703897825494826781327498026208607363333709440828590882906997105292652492252020249270837003228707296681658059923585521083537386288293310440229432857187618495544306827561198130317323793574589558703095250959347313221067728830800549957778014068537177017760948836452351351478721716770619558148399378822799463361533591820452437815532728997365618587035004342273891540851753967251741244502581847288388664741940567100917502001414051640670137478429355101912378660457561029779428039710735551428491404412425921660081034691347131584325017256745575884746573102738793062746870669512871271149890820546466189865810645580984365173375073082411147686564918795296846195884001437649400661765917731149732069033222667304602389192569694702622344349002869314183032606819633812000684904400)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1882543289424571575942251757692302261608791838149512426950382826340062132992850242]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 323 s20 14336 (Replay.Compact.unpack 323 14336 789356892397517112526675021445695171669243153002212222663483140290887581902003675934315064692053546342582369704827983598100371324128994476688336887986849368470711165862774801878040548429274318915946479189626441865029575811271246935505824551289742145506952679465985562115578299348989285958951159977327963362546457726705836200014586291527671447919775574860298354429013089610913515725887025692066418065605421573852948263804192989000533498878925790102533441664540139510288985099389533534281221368668732561778067407058527386609658475587251350459199400469926284917004072851817314921654396421995937543437015672694225362979274513577116226808970604693311426006909351440049231390349209007437605491274523699206608670442595819734432991186039283035060811507507917092097216152552554782413842588883914636375147711682169730684053682481585863358269248485623551578932928589881630930836867853136704846803556919846589345136495393964347841918096872849716844729902421669036516313968637067337531021115190039786942143547993765079012859775512020443874380308061773116959329837732000208947319682910374604225982336652378299282847700074775997525923805726315339822282278048697841523582147033069213549421452726564868524051014300161358022406913933003345016968314528619973596045275147308654846662894149604626680320802507269936957867700906315618704984601976343576283428612567639812436632540930639225794576573168552039731809779770032849050286577643940007581204647946304388485213008261649638991588000981139094603676542993109329424875185042236618912919015311504601848455414009977141330232084840525004212756237248957684847403536713355107056475411672838145129788108521861764431587044992307141626685497596392040383991038101872594035451276226238676179380487897481142437142218991615870644)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566539144127393548362685276175675659750036535706849752336380375600378150920 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))) 14658
  rw [show get s21 14658 = 32566539144127393548362685276175675659750036535706849752336380375600378150920 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566539144127393548362685276175675659750036535706849752336380375600378150920)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b116 : f 116 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566539144127393548362685276175675659750036535706849752336380375600378150920 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566539144127393548362685276175675659750036535706849752336380375600378150920 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=72 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=233 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b49,b61,b63,b65,b76,b77,b84,b86,b112,b113,b116,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
    exact eq.mpr (j6.mpr trivial)
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
    exact eq.mpr (j7.mpr trivial)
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
  have b116 : total t p u 116 = true := by
    have eq : total t p u 116 = true ↔ (∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 51 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 51 (by decide)]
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b49 b61 b63 b65 b76 b77 b84 b86 b112 b113 b116 b125 b127
