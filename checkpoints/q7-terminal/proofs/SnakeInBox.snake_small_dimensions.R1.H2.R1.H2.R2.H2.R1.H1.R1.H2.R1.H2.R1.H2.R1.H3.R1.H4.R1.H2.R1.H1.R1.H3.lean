import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4309253) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 13745036271623)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741)))) (.fork (.fork (leaf 22541666230281) (leaf 653673446876986924340606976004)) (.fork (leaf 18143619719177) (.fork (leaf 4227337) (leaf 14844279480323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 663578176264681548157429039108)))) (.fork (.fork (leaf 4243725) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4292879) (leaf 4374799)) (.fork (leaf 79715733987337) (.fork (leaf 18143082815497) (leaf 44531361882121))))) (.fork (.fork (.fork (leaf 44532435656717) (leaf 79716807745549)) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 79720029102097)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46732801187861) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 4325653)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 31339772583959))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106112023) (leaf 48929945329673)) (.fork (leaf 48930482233353) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4374809) (leaf 85214231765019)) (.fork (leaf 85218258296859) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (leaf 18143888236557)) (.fork (leaf 51129505521691) (.fork (leaf 51129237069845) (leaf 34636831121435))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52231030431771)))) (.fork (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 35736342732817))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160)))) (.fork (.fork (leaf 4227361) (leaf 4342049)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 723006552590849304252500951044)))) (.fork (.fork (leaf 4276517) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 31339772715047) (leaf 34638307647527)))) (.fork (.fork (leaf 4210983) (leaf 4309287)) (.fork (leaf 57727112241189) (.fork (leaf 57728185999399) (leaf 732911281978543932467369508872))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))) (.fork (.fork (leaf 66527500378153) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4210987)))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 61027123585067) (.fork (leaf 34637770711055) (leaf 61027123585063)))) (.fork (.fork (leaf 96211495673895) (leaf 61026049777679)) (.fork (leaf 96210421866511) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4358447))) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4358451))))) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 65424633258007)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65425170161703) (leaf 100613300412471)) (.fork (leaf 65424633159703) (.fork (leaf 100609005248535) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 66528439902263)) (.fork (leaf 4210999) (.fork (leaf 4276535) (leaf 4325687))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374839) (leaf 31339772813353)) (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 31339772715033))) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 35737953542185))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 34638576115739))))) (.fork (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 68723570860077)))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356146207) (.fork (leaf 34638576148527) (leaf 34638307647519)))) (.fork (.fork (leaf 69823216672815) (leaf 787387293610796814962434359326)) (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4211007) (leaf 4260159))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292927) (leaf 4358463)) (.fork (leaf 35738356228129) (.fork (leaf 70922862567457) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 802244386511778662864833232900) (leaf 4227397))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47834057990151) (leaf 807196751205625974773244248070)) (.fork (leaf 52232641437767) (.fork (leaf 4391239) (leaf 817101480593356629586108497930)))) (.fork (.fork (leaf 4391243) (.fork (leaf 61028331806791) (leaf 61029271347279))) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 55] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856716879) (leaf 53331750412305)) (.fork (leaf 62127843434513) (.fork (leaf 62128917192721) (leaf 831958574084535202057401466896)))) (.fork (.fork (leaf 831958574674898568059919368264) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4309329) (leaf 4342097))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391249) (leaf 50033618231379)) (.fork (leaf 48934106603603) (.fork (leaf 64327135158293) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709))) (.fork (leaf 4342101) (.fork (leaf 65427317907539) (leaf 65426781003847))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65426781003799) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)))) (.fork (.fork (leaf 66528440164439) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882073) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 68725718605909)) (.fork (leaf 68725718556701) (.fork (leaf 861672761804897222335639683100) (leaf 4227421)))) (.fork (.fork (leaf 4342109) (leaf 53332287299617)) (.fork (leaf 4366867) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 65427989127267)) (.fork (leaf 57731273482279) (.fork (leaf 66528037642343) (leaf 66527500754985))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528037642341) (leaf 66527500738601)) (.fork (leaf 66528037642281) (.fork (leaf 70926621089897) (leaf 67627415068771)))) (.fork (.fork (leaf 61030076801067) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 68727060930605))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 62129856929871)) (.fork (leaf 62129856929839) (.fork (leaf 62129856897071) (leaf 62129856700463)))) (.fork (.fork (leaf 61030076637231) (leaf 906244044492249402425136169038)) (.fork (leaf 4260207) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627952005219) (.fork (leaf 65428660183091) (leaf 67627683438643)))) (.fork (.fork (leaf 68727597867123) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306044981))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 70926889590901) (.fork (leaf 69827109511283) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 926053502972486242928262037558) (leaf 4211063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325751) (leaf 70926621024345)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289)))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732068443) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 70926889607277) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 69827243663423) (leaf 4235779)))) (.fork (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 107211310260227) (.fork (leaf 89619258433539) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 960700713901814876047806603268) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4538757))) (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 109410601984131))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 110510650499207) (leaf 110510650499205)))) (.fork (.fork (leaf 114912455172233) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783))) (.fork (leaf 113811198697607) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4505999)))) (.fork (.fork (leaf 4538767) (leaf 4571535)) (.fork (leaf 88520417992841) (.fork (leaf 114909770817679) (leaf 88520417992721))))) (.fork (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 123709085196433) (leaf 4424081)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456849) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136348821) (leaf 117110136283269))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1000319631452557349114944307220) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 1005271995260933923337441165334)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4522391))) (.fork (leaf 120407194820635) (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (leaf 88521223397525)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 4538783)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 141302345244833)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413499013)))) (.fork (.fork (leaf 125905692565637) (leaf 1044890913106860332580175134758)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 4407719) (leaf 4555175))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102816082665643) (leaf 97318390292525)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4506029) (leaf 131404458746027)) (.fork (leaf 131404458745999) (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 4407727) (leaf 4571567)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827)))) (.fork (.fork (leaf 133602945163315) (leaf 101717107974323)) (.fork (leaf 134702322458677) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4473269) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)) (.fork (leaf 4407735) (.fork (leaf 4473271) (leaf 106115288719541)))) (.fork (.fork (leaf 136902151184565) (leaf 1089462195056333738122914496568)) (.fork (leaf 1089462195056333739222426124344) (.fork (leaf 1089462194798065810292098662456) (leaf 4424121))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473273) (leaf 4555193)) (.fork (leaf 138001260109979) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 140200686117047))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 140200551866551) (leaf 140200551833775)))) (.fork (.fork (leaf 140200551833759) (leaf 106115691389089)) (.fork (leaf 106115557171361) (.fork (leaf 106115288670369) (leaf 141300197695649))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 119311307448517)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)) (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 4407751)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587975) (leaf 128106595147973)) (.fork (leaf 128107668906183) (.fork (leaf 128106595147913) (leaf 128107668906181)))) (.fork (.fork (leaf 119310502109321) (leaf 128106595131529)) (.fork (leaf 128107668971721) (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 123709622460617) (.fork (leaf 132506789224649) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587981) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851)))) (.fork (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4506063) (.fork (leaf 114912858317001) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 123709085573321))) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132506252353743))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 4473299) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)))) (.fork (.fork (leaf 4407767) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 123709622493385))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904298930377) (leaf 121510733373595)) (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 138003407790235)))) (.fork (.fork (leaf 123709890978005) (.fork (leaf 123709890977997) (leaf 123709890928845))) (.fork (leaf 123709890928797) (.fork (leaf 123709890863261) (leaf 123710025195735))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025195727) (leaf 140202833862875)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 140202833862863)))) (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 140202699514015) (.fork (leaf 141304358772959) (leaf 141302345490593))))) (.fork (.fork (.fork (leaf 123709890961569) (leaf 141302345474209)) (.fork (leaf 141302345441441) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (leaf 4588001) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 132506789404873))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 1208304440598833875863278518376)) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321)))) (.fork (.fork (leaf 4588009) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 129207851638955) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 140203907735787)))) (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485263)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203773452495) (leaf 140203773255855)) (.fork (leaf 141304358904047) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451))) (.fork (leaf 135805995344083) (.fork (leaf 138005018599603) (leaf 134706483601589))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1238016210762704572061983342708) (leaf 4473333)) (.fork (leaf 140204310421687) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 4497955) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791611))))) (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140203773386943) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4432411) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 4588031)))) (.fork (.fork (leaf 141304359002337) (leaf 141304358969569)) (.fork (leaf 141304358904033) (.fork (leaf 141304358904001) (leaf 141304358772929))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2105473) (leaf 98416021889041)) (.fork (leaf 99515533533201) (.fork (leaf 137998441078801) (leaf 138000454344751)))) (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 11274616843) (leaf 11275427880))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 24 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩,⟨(jointC h 4 1 11 0 (by decide)),⟨(jointC h 4 0 19 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 9866182672))))) :=
  ⟨⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176))))) :=
  ⟨⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 10201751576)))) (.fork (.fork (leaf 11275493416) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176))))) :=
  ⟨⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) :=
  ⟨⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 19 0 (by decide))⟩⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 131951596797976) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 16107044899) (leaf 16107462768)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩,⟨(jointC h 11 0 32 1 (by decide)),⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩,⟨(jointC h 11 0 55 0 (by decide)),⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩,⟨(jointC h 16 1 41 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))))) :=
  ⟨⟨⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩,⟨(jointC h 19 0 26 0 (by decide)),⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 37 0 (by decide))⟩,⟨(jointC h 19 0 38 0 (by decide)),⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131952670539816) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 100067638165556))))) :=
  ⟨⟨⟨(jointC h 19 0 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 105565330604086) (.fork (leaf 112162400469046) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 112163071557696)))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 13690830915)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 14227767363) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 131955086458956) (.fork (leaf 116562057658446) (leaf 117661569302606))))) :=
  ⟨⟨⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131955220676686) (leaf 117661971955796)) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2236427)))) (.fork (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163))) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771))))) :=
  ⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 11 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩,⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3678219)))) (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3940363))))) (.fork (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 19932512272) (leaf 20335165456)))) (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 30938365968) (.fork (leaf 32280543248) (leaf 33354285072)))) (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2433171) (.fork (leaf 2482323) (leaf 2531475))))) :=
  ⟨⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3285139)))) (.fork (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3596435))) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579))))) :=
  ⟨⟨⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 55 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 22 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩,⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 18321965080) (.fork (leaf 19932577816) (leaf 20201013272)))) (.fork (.fork (leaf 20335231000) (leaf 20737884184)) (.fork (leaf 21543190552) (.fork (leaf 22482714648) (leaf 23959109656))))) :=
  ⟨⟨⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 11 0 7 0 (by decide)),⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 25 0 (by decide))⟩,⟨(endpointC h 11 0 31 0 (by decide)),⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 49 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764416024) (leaf 25301286936)) (.fork (leaf 25569722392) (.fork (leaf 26911899672) (leaf 28925165592)))) (.fork (.fork (leaf 29462036504) (.fork (leaf 30133125144) (leaf 30938431512))) (.fork (leaf 32280608792) (.fork (leaf 33354350616) (leaf 34293874712))))) :=
  ⟨⟨⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩,⟨(endpointC h 11 0 61 0 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 26 1 (by decide)),⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩⟩,⟨(endpointC h 11 0 47 1 (by decide)),⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236451) (leaf 2301987)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2531363)))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3088419))))) :=
  ⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3743907)))) (.fork (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940387))) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587))))) :=
  ⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 47 1 (by decide))⟩⟩,⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322096168) (leaf 18858967080)) (.fork (leaf 20335362088) (.fork (leaf 20738015272) (leaf 21543321640)))) (.fork (.fork (leaf 22885498920) (leaf 24764547112)) (.fork (leaf 25301418024) (.fork (leaf 25569853480) (leaf 26912030760))))) (.fork (.fork (.fork (leaf 28925296680) (leaf 30133256232)) (.fork (leaf 30670127144) (.fork (leaf 30938562600) (leaf 31072780328)))) (.fork (.fork (leaf 31609651240) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 34294005800) (leaf 18322145326)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 11 0 (by decide))⟩,⟨(endpointC h 19 0 22 0 (by decide)),⟨(endpointC h 19 0 25 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 41 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩,⟨(endpointC h 19 0 59 0 (by decide)),⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩,⟨(endpointC h 19 0 35 1 (by decide)),⟨(endpointC h 19 0 37 1 (by decide)),(endpointC h 19 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 42 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩,⟨(endpointC h 19 0 55 1 (by decide)),⟨(endpointC h 19 0 62 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859016238) (leaf 19932758062)) (.fork (leaf 21543370798) (.fork (leaf 23019765806) (leaf 24764596270)))) (.fork (.fork (leaf 25301467182) (leaf 30133305390)) (.fork (leaf 30670176302) (.fork (leaf 30938611758) (leaf 32280789038))))) :=
  ⟨⟨⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 42 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 35 1 (by decide)),⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 18859065396) (.fork (leaf 19932807220) (leaf 20335460404)))) (.fork (.fork (leaf 22482944052) (.fork (leaf 24764645428) (leaf 25301516340))) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30670225460))))) :=
  ⟨⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 11 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 38 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938660916) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 18322210870) (leaf 19932823606)))) (.fork (.fork (leaf 20335476790) (leaf 20738129974)) (.fork (leaf 21543436342) (.fork (leaf 24764661814) (leaf 25301532726))))) (.fork (.fork (.fork (leaf 28925411382) (leaf 30133370934)) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 32280854582)))) (.fork (.fork (leaf 33354596406) (leaf 18322292800)) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 20335558720)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 35 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 11 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738211904) (leaf 22483042368)) (.fork (leaf 22885695552) (.fork (leaf 24764743744) (leaf 25301614656)))) (.fork (.fork (leaf 26106921024) (leaf 26912227392)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 29462364224))))) :=
  ⟨⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩,⟨(endpointC h 31 0 41 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 1 1 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 31072976960) (.fork (leaf 31475630144) (leaf 32280936512)))) (.fork (.fork (leaf 33354678336) (.fork (leaf 2236483) (leaf 2302019))) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2531395))))) :=
  ⟨⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),⟨(endpointC h 31 0 41 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3678275)))) (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 3793091) (leaf 3940419))))) (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 18322391116) (leaf 18859262028)))) (.fork (.fork (leaf 19933003852) (leaf 20335657036)) (.fork (leaf 20738310220) (.fork (leaf 20872527948) (leaf 21543616588)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩,⟨(endpointC h 37 0 25 0 (by decide)),⟨(endpointC h 37 0 26 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 25570148428) (.fork (leaf 26912325708) (leaf 28925591628)))) (.fork (.fork (leaf 30133551180) (leaf 30670422092)) (.fork (leaf 32281034828) (.fork (leaf 33354776652) (leaf 18322407502))))) :=
  ⟨⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩,⟨(endpointC h 37 0 61 0 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 35 1 (by decide))⟩,⟨(endpointC h 37 0 47 1 (by decide)),⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 25570164814)))) (.fork (.fork (leaf 26912342094) (.fork (leaf 28925608014) (leaf 30133567566))) (.fork (leaf 30938873934) (.fork (leaf 32281051214) (leaf 33354793038))))) :=
  ⟨⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩,⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (.fork (leaf 24764907604) (leaf 25301778516)))) (.fork (.fork (leaf 25570213972) (leaf 26912391252)) (.fork (leaf 28791439444) (.fork (leaf 28925657172) (leaf 30133616724))))) :=
  ⟨⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 61 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 21 1 (by decide)),⟨(endpointC h 41 0 22 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670487636) (leaf 30938923092)) (.fork (leaf 31073140820) (.fork (leaf 32281100372) (leaf 33354842196)))) (.fork (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 25301794902))) (.fork (leaf 30133633110) (.fork (leaf 30670504022) (leaf 30938939478))))) :=
  ⟨⟨⟨(endpointC h 41 0 35 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 41 0 38 1 (by decide)),⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 59 0 (by decide))⟩⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 35 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32281116758) (leaf 33354858582)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 19933298800)))) (.fork (.fork (leaf 20335951984) (leaf 20738605168)) (.fork (leaf 20872822896) (.fork (leaf 21543911536) (leaf 22483435632))))) :=
  ⟨⟨⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩,⟨(endpointC h 55 0 26 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23020306544) (leaf 25302007920)) (.fork (leaf 26912620656) (.fork (leaf 28925886576) (leaf 29462757488)))) (.fork (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 30939152496))) (.fork (leaf 31073370224) (.fork (leaf 31476023408) (leaf 32281329776))))) :=
  ⟨⟨⟨(endpointC h 55 0 42 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 31 1 (by decide)),⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩⟩,⟨(endpointC h 55 0 38 1 (by decide)),⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4309253) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741)))) (.fork (.fork (leaf 22541666230281) (leaf 653673446876986924340606976004)) (.fork (leaf 18143619719177) (.fork (leaf 4227337) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 663578176264681548157429039108)))) (.fork (.fork (leaf 4243725) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43433863553039) (leaf 668530540958600925356459376646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4292879) (leaf 4374799)) (.fork (leaf 79715733987337) (.fork (leaf 18143082815497) (leaf 44531361882121))))) (.fork (.fork (.fork (leaf 44532435656717) (leaf 79716807745549)) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 79720029102097)))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))))) (.fork (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157))))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 4325653)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 31339772583959)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106112023) (leaf 48929945329673)) (.fork (leaf 48930482233353) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4374809) (leaf 85214231765019)) (.fork (leaf 85218258296859) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4374811) (leaf 18143888236557)) (.fork (leaf 51129505521691) (.fork (leaf 51129237069845) (leaf 34636831121435))))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52231030431771)))) (.fork (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 35736342732817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160)))) (.fork (.fork (leaf 4227361) (leaf 4342049)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 723006552590849304252500951044)))) (.fork (.fork (leaf 4276517) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 31339772715047) (leaf 34638307647527)))) (.fork (.fork (leaf 4210983) (leaf 4309287)) (.fork (leaf 57727112241189) (.fork (leaf 57728185999399) (leaf 732911281978543932467369508872))))) (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))) (.fork (.fork (leaf 66527500378153) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4210987)))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))))) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 61027123585067) (.fork (leaf 34637770711055) (leaf 61027123585063)))) (.fork (.fork (leaf 96211495673895) (leaf 61026049777679)) (.fork (leaf 96210421866511) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4358447))) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4358451))))) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 65424633258007)))))) (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 100613300412471)) (.fork (leaf 65424633159703) (.fork (leaf 100609005248535) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 66528439902263)) (.fork (leaf 4210999) (.fork (leaf 4276535) (leaf 4325687))))) (.fork (.fork (.fork (leaf 4374839) (leaf 31339772813353)) (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 31339772715033))) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 35737953542185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 34638576115739))))) (.fork (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 68723570860077)))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535)))))) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356146207) (.fork (leaf 34638576148527) (leaf 34638307647519)))) (.fork (.fork (leaf 69823216672815) (leaf 787387293610796814962434359326)) (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4292927) (leaf 4358463)) (.fork (leaf 35738356228129) (.fork (leaf 70922862567457) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 802244386511778662864833232900) (leaf 4227397))))) (.fork (.fork (.fork (leaf 47834057990151) (leaf 807196751205625974773244248070)) (.fork (leaf 52232641437767) (.fork (leaf 4391239) (leaf 817101480593356629586108497930)))) (.fork (.fork (leaf 4391243) (.fork (leaf 61028331806791) (leaf 61029271347279))) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)))))) (.fork (.fork (.fork (.fork (leaf 62129856716879) (leaf 53331750412305)) (.fork (leaf 62127843434513) (.fork (leaf 62128917192721) (leaf 831958574084535202057401466896)))) (.fork (.fork (leaf 831958574674898568059919368264) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4309329) (leaf 4342097))))) (.fork (.fork (.fork (leaf 4391249) (leaf 50033618231379)) (.fork (leaf 48934106603603) (.fork (leaf 64327135158293) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863304062557166928214507588) (leaf 66528305946709))) (.fork (leaf 4342101) (.fork (leaf 65427317907539) (leaf 65426781003847)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426781003799) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)))) (.fork (.fork (leaf 66528440164439) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882073) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 68725718605909)) (.fork (leaf 68725718556701) (.fork (leaf 861672761804897222335639683100) (leaf 4227421)))) (.fork (.fork (leaf 4342109) (leaf 53332287299617)) (.fork (leaf 4366867) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 65427989127267)) (.fork (leaf 57731273482279) (.fork (leaf 66528037642343) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 66527500738601)) (.fork (leaf 66528037642281) (.fork (leaf 70926621089897) (leaf 67627415068771)))) (.fork (.fork (leaf 61030076801067) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 68727060930605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 62129856929871)) (.fork (leaf 62129856929839) (.fork (leaf 62129856897071) (leaf 62129856700463)))) (.fork (.fork (leaf 61030076637231) (leaf 906244044492249402425136169038)) (.fork (leaf 4260207) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627952005219) (.fork (leaf 65428660183091) (leaf 67627683438643)))) (.fork (.fork (leaf 68727597867123) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 70926889590901) (.fork (leaf 69827109511283) (leaf 66528440377431)))) (.fork (.fork (leaf 66528440377399) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 926053502972486242928262037558) (leaf 4211063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325751) (leaf 70926621024345)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4391289)))) (.fork (.fork (leaf 69827377979507) (leaf 69827377979499)) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739)))))) (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 70926889607277) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 69827243663423) (leaf 4235779)))) (.fork (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 107211310260227) (.fork (leaf 89619258433539) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 960700713901814876047806603268) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4538757))) (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 110510650499207) (leaf 110510650499205)))) (.fork (.fork (leaf 114912455172233) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783))) (.fork (leaf 113811198697607) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4505999)))) (.fork (.fork (leaf 4538767) (leaf 4571535)) (.fork (leaf 88520417992841) (.fork (leaf 114909770817679) (leaf 88520417992721))))) (.fork (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 123709085196433) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 1000319631452557349114944307220) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 1005271995260933923337441165334)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4522391))) (.fork (leaf 120407194820635) (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (leaf 88521223397525)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 4538783)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 141302345244833)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 99517413499013)))) (.fork (.fork (leaf 125905692565637) (leaf 1044890913106860332580175134758)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 4407719) (leaf 4555175))))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 97318390292525)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4506029) (leaf 131404458746027)) (.fork (leaf 131404458745999) (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 4407727) (leaf 4571567)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))))) (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827)))) (.fork (.fork (leaf 133602945163315) (leaf 101717107974323)) (.fork (leaf 134702322458677) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))) (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4473269) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 106115691389111)) (.fork (leaf 4407735) (.fork (leaf 4473271) (leaf 106115288719541)))) (.fork (.fork (leaf 136902151184565) (leaf 1089462195056333738122914496568)) (.fork (leaf 1089462195056333739222426124344) (.fork (leaf 1089462194798065810292098662456) (leaf 4424121))))) (.fork (.fork (.fork (leaf 4473273) (leaf 4555193)) (.fork (leaf 138001260109979) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 140200686117047)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 140200551866551) (leaf 140200551833775)))) (.fork (.fork (leaf 140200551833759) (leaf 106115691389089)) (.fork (leaf 106115557171361) (.fork (leaf 106115288670369) (leaf 141300197695649))))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 119311307448517)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)) (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 4407751)))))) (.fork (.fork (.fork (.fork (leaf 4587975) (leaf 128106595147973)) (.fork (leaf 128107668906183) (.fork (leaf 128106595147913) (leaf 128107668906181)))) (.fork (.fork (leaf 119310502109321) (leaf 128106595131529)) (.fork (leaf 128107668971721) (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 123709622460617) (.fork (leaf 132506789224649) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829)))))) (.fork (.fork (.fork (.fork (leaf 4587981) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851)))) (.fork (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558))))) (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4506063) (.fork (leaf 114912858317001) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 123709085573321))) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132506252353743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 4473299) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)))))) (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)))) (.fork (.fork (leaf 4407767) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 121510733373595)) (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 138003407790235)))) (.fork (.fork (leaf 123709890978005) (.fork (leaf 123709890977997) (leaf 123709890928845))) (.fork (leaf 123709890928797) (.fork (leaf 123709890863261) (leaf 123710025195735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025195727) (leaf 140202833862875)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 140202833862863)))) (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 140202699514015) (.fork (leaf 141304358772959) (leaf 141302345490593))))) (.fork (.fork (.fork (leaf 123709890961569) (leaf 141302345474209)) (.fork (leaf 141302345441441) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))))) (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (leaf 4588001) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 132506789404873))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 1208304440598833875863278518376)) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321)))) (.fork (.fork (leaf 4588009) (leaf 131407411962059)) (.fork (leaf 138004481728715) (.fork (leaf 129207851638955) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 140203907735787)))) (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485263)))))) (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 140203773255855)) (.fork (leaf 141304358904047) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451))) (.fork (leaf 135805995344083) (.fork (leaf 138005018599603) (leaf 134706483601589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1238016210762704572061983342708) (leaf 4473333)) (.fork (leaf 140204310421687) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 4497955) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791611))))) (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140203773386943) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 4588031)))) (.fork (.fork (leaf 141304359002337) (leaf 141304358969569)) (.fork (leaf 141304358904033) (.fork (leaf 141304358904001) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087))))) (.fork (.fork (.fork (leaf 2105473) (leaf 98416021889041)) (.fork (leaf 99515533533201) (.fork (leaf 137998441078801) (leaf 138000454344751)))) (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 11274616843) (leaf 11275427880))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176)))))) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 10201751576)))) (.fork (.fork (leaf 11275493416) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 131951596797976) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 16107044899) (leaf 16107462768)))))) (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 105564391079976) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 100067638165556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 105565330604086) (.fork (leaf 112162400469046) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 131953610063926)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 112163071557696)))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 13690830915)))))) (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 14227767363) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 131955086458956) (.fork (leaf 116562057658446) (leaf 117661569302606))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 117661971955796)) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2236427)))) (.fork (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163))) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3022859) (leaf 3088395)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3678219)))) (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3940363))))) (.fork (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 19932512272) (leaf 20335165456)))) (.fork (.fork (leaf 20737818640) (leaf 21543125008)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 25569656848)))))) (.fork (.fork (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 30938365968) (.fork (leaf 32280543248) (leaf 33354285072)))) (.fork (.fork (leaf 2236563) (leaf 2302099)) (.fork (leaf 2433171) (.fork (leaf 2482323) (leaf 2531475))))) (.fork (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3285139)))) (.fork (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3596435))) (.fork (leaf 3678355) (.fork (leaf 3842195) (leaf 3858579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 18321965080) (.fork (leaf 19932577816) (leaf 20201013272)))) (.fork (.fork (leaf 20335231000) (leaf 20737884184)) (.fork (leaf 21543190552) (.fork (leaf 22482714648) (leaf 23959109656))))) (.fork (.fork (.fork (leaf 24764416024) (leaf 25301286936)) (.fork (leaf 25569722392) (.fork (leaf 26911899672) (leaf 28925165592)))) (.fork (.fork (leaf 29462036504) (.fork (leaf 30133125144) (leaf 30938431512))) (.fork (leaf 32280608792) (.fork (leaf 33354350616) (leaf 34293874712)))))) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2301987)) (.fork (leaf 2433059) (.fork (leaf 2433187) (leaf 2531363)))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3088419))))) (.fork (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3743907)))) (.fork (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940387))) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18322096168) (leaf 18858967080)) (.fork (leaf 20335362088) (.fork (leaf 20738015272) (leaf 21543321640)))) (.fork (.fork (leaf 22885498920) (leaf 24764547112)) (.fork (leaf 25301418024) (.fork (leaf 25569853480) (leaf 26912030760))))) (.fork (.fork (.fork (leaf 28925296680) (leaf 30133256232)) (.fork (leaf 30670127144) (.fork (leaf 30938562600) (leaf 31072780328)))) (.fork (.fork (leaf 31609651240) (leaf 32280739880)) (.fork (leaf 33354481704) (.fork (leaf 34294005800) (leaf 18322145326)))))) (.fork (.fork (.fork (.fork (leaf 18859016238) (leaf 19932758062)) (.fork (leaf 21543370798) (.fork (leaf 23019765806) (leaf 24764596270)))) (.fork (.fork (leaf 25301467182) (leaf 30133305390)) (.fork (leaf 30670176302) (.fork (leaf 30938611758) (leaf 32280789038))))) (.fork (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 18859065396) (.fork (leaf 19932807220) (leaf 20335460404)))) (.fork (.fork (leaf 22482944052) (.fork (leaf 24764645428) (leaf 25301516340))) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30670225460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30938660916) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 18322210870) (leaf 19932823606)))) (.fork (.fork (leaf 20335476790) (leaf 20738129974)) (.fork (leaf 21543436342) (.fork (leaf 24764661814) (leaf 25301532726))))) (.fork (.fork (.fork (leaf 28925411382) (leaf 30133370934)) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 32280854582)))) (.fork (.fork (leaf 33354596406) (leaf 18322292800)) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 20335558720)))))) (.fork (.fork (.fork (.fork (leaf 20738211904) (leaf 22483042368)) (.fork (leaf 22885695552) (.fork (leaf 24764743744) (leaf 25301614656)))) (.fork (.fork (leaf 26106921024) (leaf 26912227392)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 29462364224))))) (.fork (.fork (.fork (leaf 30670323776) (leaf 30938759232)) (.fork (leaf 31072976960) (.fork (leaf 31475630144) (leaf 32280936512)))) (.fork (.fork (leaf 33354678336) (.fork (leaf 2236483) (leaf 2302019))) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2531395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3678275)))) (.fork (.fork (leaf 3678403) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 3793091) (leaf 3940419))))) (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 18322391116) (leaf 18859262028)))) (.fork (.fork (leaf 19933003852) (leaf 20335657036)) (.fork (leaf 20738310220) (.fork (leaf 20872527948) (leaf 21543616588)))))) (.fork (.fork (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 25570148428) (.fork (leaf 26912325708) (leaf 28925591628)))) (.fork (.fork (leaf 30133551180) (leaf 30670422092)) (.fork (leaf 32281034828) (.fork (leaf 33354776652) (leaf 18322407502))))) (.fork (.fork (.fork (leaf 19933020238) (leaf 21543632974)) (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 25570164814)))) (.fork (.fork (leaf 26912342094) (.fork (leaf 28925608014) (leaf 30133567566))) (.fork (leaf 30938873934) (.fork (leaf 32281051214) (leaf 33354793038))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (.fork (leaf 24764907604) (leaf 25301778516)))) (.fork (.fork (leaf 25570213972) (leaf 26912391252)) (.fork (leaf 28791439444) (.fork (leaf 28925657172) (leaf 30133616724))))) (.fork (.fork (.fork (leaf 30670487636) (leaf 30938923092)) (.fork (leaf 31073140820) (.fork (leaf 32281100372) (leaf 33354842196)))) (.fork (.fork (leaf 19933085782) (.fork (leaf 21543698518) (leaf 25301794902))) (.fork (leaf 30133633110) (.fork (leaf 30670504022) (leaf 30938939478)))))) (.fork (.fork (.fork (.fork (leaf 32281116758) (leaf 33354858582)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 19933298800)))) (.fork (.fork (leaf 20335951984) (leaf 20738605168)) (.fork (leaf 20872822896) (.fork (leaf 21543911536) (leaf 22483435632))))) (.fork (.fork (.fork (leaf 23020306544) (leaf 25302007920)) (.fork (leaf 26912620656) (.fork (leaf 28925886576) (leaf 29462757488)))) (.fork (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 30939152496))) (.fork (leaf 31073370224) (.fork (leaf 31476023408) (leaf 32281329776))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨bLLLRRL h sub fit,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨bRLLRRL h sub fit,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨bRRRLRL h sub fit,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,43893531317140859200334999466348547,290172304045878823540396036,29856974738307892275596510602104838,329669314667782341886561420658827857927,1862084285640941804983915515915,29856945013238511299420266272559116,249914984625692740376979467474434691085,2436488464164506157716462047249,25828090138671026999318,312389269503788992339116074812773699607,15659842670925289361162544214577177,20690494333762205640413192758431774,2535586541190792238241093783583,186104251986542214890497141950568992800,305741587804228498985678562294759821345,186104251986539797038821883895200616482,43974660955555465882030788471492643,204715715923834479875035254791665913894,22717804197570936019325552790081579,2228539930171862519384753442864,2795589178279578608743152335584827031729545696354209435700,43567507215594198805125342282715190,252573765135816230549585931142220648503,42512821916204311943080085215842360,180786690887057399296261342489443831866,180786690887057399296261375476134842428,4536095224758256227553485590589,32886730854116157514563312765433374896712696565825,329669314529127012267222960764056244290,2177945403340812686520137377560824216293443,204715716399240931661029344854877540421,13738239170499473369203402596375472641592135750,43567269502090665129625028923592776,252573765581478272060221599536183152714,186104251986542214742670987781759832140,20771485298711682736296312020930639,196739373710084838569004015051107209296,4753999269073820604872522731601,180786691055417244786286724495748370515,142012026964,3169205089899514502266808701013,139864739926,140940972119,145237708888,110339657818,3644650234838908657026756776027,297766625527204496884829708158133866589,3644650234838908665822849798238,252573765135816230549585931148931764319,319035490701483669729178003869753413728,24989711405599679413259709092335714,35569088025425112076388,42269670743487100654289191162679398,29856974738307892383682901658996839,2951377208353343733151826251880,149531234409,129667010666,139865002091,212692057483959033993285391561339703404,212692057414605377573633345066795798637,129667797103,3644632100508856551023087980656,319035490701483669729123960674224967793,319035409552038214789150206248841384050,15578396065443909484708332898619508,101030090274871637800221066389944143989,3723878398533872701730916634744,28337441763843861024890,89890959698279191670569504613909279752165148332186,2341300881777161219535163002824500014649528,11374430968161138355355350472464063394222444743,187405197771446109934424271,35537218121318102752085457021636816,212692057929625910616795628322530791634,2206991148294064896001969964121238533673771585601999573204,162180745131974368052331511499049046233,329669314667782341886561352488838500570,212692057483959033993285395959386706139,2373971972710087527704672076399106611384541,24795072277005084692702,1687921509493019135519189357513169085173985,25962752021863400093072131648688362,15253996386682796349179506987929852,19554580369218378997851973474095369,25962752021863400093065534578921738,25962752094399687139706233443356939,19797345269583599251689457998795043,24795072468312591208834,2386962401145605499596176658819,19229546761166655046053559698624901,200727545010068634460472869235045372305,6277865074778133471778691914691071778287936474389873988030,419653481929143676908019451788986109324658822093078421044308742595,37635699906014291104196,1644360053834124851057981014944967000494575,51227305336386682354302058075282020379156634140684009803780607]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1564260364538584671739300227027475326444352344389074722779670202629914804968358294401198676453575916605562225943254455554896026770426546892803858742945907252181694619777516301073852189107918302927484958562885457664395541395441422413904605948154084823671726756225919114737425572182730189079420836988737335961167282197705523896521947370507176046469191703743585294316177876837415045920133001393194611280946342925365848806622381935756157973937547777513929105848808702877390031124226652285187661518860357091326733843155669541956276069671287371729833084392251679158070199163292965099146031470769097459810445723887842770843171462408460403296529349770599951306698123052027681019002800638502079139774987729078352306168751650999067467014595963232253832583560084621305859950030913246016341995122899657746124715938195066679468303896070563022844153865308521359473209550694057069262048942933650459656827282963588754543667186321380372295853651711104450404632895512455597862528095422683553983510495920512626996912019392330403188963369340715960860275186227083999525169630389077721178994051676553318732809511050083331414508425314664032514127001751067989858558212265737411978785435942654526480880111856402390718988543479627579629468922817105193775082726643794711869267252900218355271358076556662061616155938099033098811603706650953599305544000159219211573509514436050286429359478520301299614437461279207234284627610391530109840853354752497656526718980296461488725694920632833273152016330863121252290999216856628638119654980055575743323937603273797796583630244073922668491027412589208611253435687272455649754299418384298312055110729386991762828811837173037011663167663656613417472004612616173007123426777274216473594124935417723359272108036753808688864533471190607768297280842914766719015412084922898716370503188364323107641551434780752351224929808783875303516161568423232771934695147277078683455967295122279418980420265252963227299428225202129613517391098667066922101890405607084279747354579836470182349081265141360826366924496427376983434349804562600249566890454738157354043010607477244783635415099923643309821794515689351219693635984615313068058077471696531680913875874617886017416136903591586800908193712891249921749881123881861806369674347496304634320126715664972316370818536171432285329339458344437532200300334471923933693180803274784588909294640739980761223401100568864372849924416040790325874222615139116587040551643121143463733911131510675011107104109722929722636055194387364487634748686652501065377392131159947913311329296404946536013872666812682949561059914362020698593838880811728971785075065826803214382423037684607263309040972946010426248711634332795943614769256482585004956740425602724959135881739801786181480204089133581519708890269920121463284874349415166977762000095847771788816629421570589692521827803304911318153353119313833514109273429013807966740177883324501663230044878589970487687827896544234779391454531954006220373380509344383723658875023266128921045138783748175554061435234306641545593505544163402088201409766115751134030324320249376664336096202716495472995591370955910677232720319653389113443173505958931603955646062726256435662734)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1290475696832765104652269197362967413690889,162181475219470175152569332468890636819,196739374185455023761037313553412002325,297767842154864438560189097180766671382,24016036828635119678110564402598424,265862232723678548598829126245079847450,196739374353883778023159022993400926792,1611688954707015909566456712245478370316976,51227305336380835277316964934139294846111291921484033786548944,3451292827480769236865044179179914983252713671084220053893231152632530,2177964678688214697677821434983189379027670,419654085315631801130055861176854311588710087123326964049968009945,149554458118347751788493894409687274264,3451292827480769236865044179179914983252713671084220053893231152632602,265862476172014914599720371987679810332,3437806266905655714857417614760790520534713033707948611355602606887716,43162096766047774152942870219264805,186104251986539797038821883895201076006,2177966007916359039027399922791764577489826,43242750948432238402841872903017381,51227305336380835098883772116315223582606211806952184366928806,24795162546927979762600,28162508976342557935238380411552616006197377426598368271088781072232387519,28162508976342557935238380411552616006197377426603204565473722069819364327,28162508976342557935238380411552616006197377426598368271088745887860298744,232516966680775269396288474411501152901792323482797185048321455069867035890682,102810664043855885774916944779505248726965914358200103012318456761397409382017843160678931017141195775]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4148257178915670910967850209339922165641270363337589619674234999162452557558244032806903168297178621831808865127407611041095277239452163959884698920700603437068329464368010323979604791763893297933008759036289567547498537761897330955797420988438154113446039368779806796222720155384916985901001904856905564714070383772196103297400705436070405172846859758397076226309649786309426801750715749184032004097245972025775472375406738967886496222703703320521022350345065011820365808954193006047977202986219865891001131278740498088379389113608012756872234375246555799505938125916195792327830971970263644373614495442239083141495743085299684266440301293309917997749491025245653008711210463332293120432425820953354022866771636564561732830460492215506962125340921014681606352405249873414471399248558404167012079920134061216877950897203266885727510649956148917381293083914332838056706999530672287350565093009023646671495642102011203138070890102413155140082425257332005763922747582192245036178231275650790248600985389719086338028466788535725779770623175619420686497822319347416795796450238111927700716198105961322605346550314231228871632307779824710334520088907261196954720201129689375262435497613710867250778319695992035168489605525463349976500262374325509476381349829150159321886180566039019416217729291625846609980786791807059548046264461684737395150290926081051074970989718701611211517903561970326010660719690593154834650557612029895429981397570984921047110341530774877498562440679794865566995625388802101507502294834755352161669388351162400523721379934597208750119084349115944811143028879610776475758002370688355267601204360195177696010512728246551188602552912563453487438144740133674906808775031668533763953061484141078172060538736999416971858721524076633463945448502373375519818289785428847955897029536089814433916454198253568737980580272741602203555881242463151104890775082404837869994996395987277147106531231799046268865827260466284666171910561078148097216786930422449863321794603530008055908354355043781331375653461034628103353102495904339160800199719363500102627216150001870146663855662975337116844993759490604915680298490942934319127773114707418062698460070787124498369658562722294240258971586449323732117818019056543610650930326451386693870167425589374026753633062330788146867692092256726532329378567745053388260711478149849501411304776288577514928995993523926928665645944611510819667234369999315084361749585411531106620589154892535377683803390741601618805050253552134781380450863935086287763316510594750190986496675062151598602249649259569844095420034639482232426034016586622594835002225236079830221454728310429289499584367164041193838083030229970184237659679723130277411031745795135607398421898014134943123926191311421756801810785830908430886693485841888401094905605089793823484416408480762124851993369010589195070428797266041040247930127381758942811464941418699721935671098937330553814092198237930444985765069271731682)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30830530399284353119650688324736267,252567355894381476621443718037472711949,3208861485626584720714412201230,3149471794041146863022618121487,365496944164217735147488438181632586721692173556319802464589030889038428116240,367306195558550801102716224933226108324551693729761004323817850797335696315665,3453613976687171530710600556847717534314885057119594090646563781398476732637811989,3723878398533908730527130326296,265862476172014914599720371986606069017,297767842154862020708585894520412968220,29856945013238511299349896722158877,38944762048520955705410162441327903,25962722349988821341376621411570978,69726994912656807556436563706781235142648781598334656650374629068946799704607135230199144110657803556,312389269503778111859021455581239776550,265862395022569459364472591800288679208,329669314667782341886507307093751010603,32454242362093741088905258800256302,2911758290802637286683556648239,10544766670267242479508822560052658959946198951089966421298,25962752089563983969351706162402613,1039013190756094568318673427504018038087775711162241318935157068836109381952081782309507208503,4912455596463784758257670165817,319035409552038214493930241276427375930,25962682735907564155164629111149884,36348465030176330186136438178846014,297767761025218770251015761027040023873,126832664761222304929989688255292483895633899601035495702793759018457081592267524533556547,305741587853746100557093773290724791620,2504627776457083889428273678758212391048520,34888101785837554388561591848637769,149533594954,34887794776707811614253449079100748,244597423605431251003163465779297949006,25962752089563983807211123655054672,7405832655303098032860190200639126858159774909499028280658,41657524977320113908159717963498964063937754142038,44616326191921110247496144681117883505355594830236580794364692081554134359,127618220568187833417452039377167062362,249914984625687903935524994637622908252,4912455596463820795857493038429,38944762012252738377101318684677470,329669314529129430118844100839923422560,212692057454238801643915383324452230498,308309292158608256831067491,503904675830697247780014159889226625718343181033878627592640960381308416464228,329669314529127012267078770800868201829,44542568424457712653901311507502439,212692057454248473050364196373801211241,41945152189828673927506035142104426,17841908446492996245775707139115049466559206774,32453915510860388548708134814193017,2693952182760441666778899551612,3268289863133308068728265839997,111667484549423647675255799283955832194,4912454387537965143628763895173,496667670253364985566040973326183631477513806992276092340174861380813845861768,30830530399284353119650679734310282,38944613459448024221507322953864589,2911758290802529200292499756430,3941850149484205748954369037711,291121621541477460303176515840265360785,3704068939758483449699226031506,272039155107890258894394771,2674044785497858175912212895127,24502874109260193320881697697502617,24502874146735860711267074377717148,256314707251160942759384477,1644360053834124834132871930343378427254174,93547479149359239161017481551176551293468415759780,987816540688065477514866987859479358607506060278568357,200734117808355358642840545602935657895,1481023850745307100354381416260042962179496,1101580559825538042718301262144090851154053824177018283,30506011845625926320801133582652846,196739374353872897248060642359234532784,40242836263157024156072184019195315,170161873261493698349549149023181215158,1481004570367263352856031381048371540399543,29775706427637671673137684370494904,24503042583951422942627205405414841,25962752089563983933327306921514428,1039013189723844193661941105589590722652707464850851684526701470198242412521252481815984674240,289791419692923541869961864077247124930,1225163417241994066515199062211524108752326,30506011845625926320801136804271559,493049167464698857873969402508440186405806219781202220155535603371760955069897,134470283181828374355261384539073572209962262992330,32453915510862602248077773164025292,42350324925871564904188193846433229,42674843479529991630971349867009486,42837340469862738669863241236420052,42999599746691952033254819246708181,42351295550656486791777422346950102,42675318935560134062768136188401112,43486615319706200879726026239841753,504809301527863780556760808209606999998446852789078944499199222756370237789659,497572295950531518342787621646564005757617478747476409246733123755875667187164,495763044556198456204209347469581309246117235046803170875210390496946419045853,499381547344864587311195940751102806366531922067604438501443439997193704347102,504809301527863783971675830673385052047153952598806339940793014247564632298975,501190798739197652864689237391863554926739265578005072314559964747317346997728,45110475893359959425771834543511009,45434994447018386152554990564087266,138791065059,138791327204,138789754341,138790016486,138790802919,138791589352,138793424361,41944676733798531495709248820712938,41944914447302065171209562179835371,5120248157181329974775091893740,139867362797,42269195287456958222492404841289198,42269433000960491897992718200411631,42269928198736575439057253054944752,145238496753,145237448178,145239021043,145240331764,145236661749,145236923894,145237972471,145238627832,145238758905,489430664676032723352067786763140637236684432950673557087708762380319275259386,489430664676032726766982809226918689285391532760400952529302553871513669768699,146310075900,146310862333,146312435198,44218049870799285927118155486926335]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 185752311854252374364899449960699944667068197373446662143299621236197023379808190891846768412328169074299741684438470848247201094680034261144254936019385988581484375384121869676416096317865781101042799662117965498646887849859105616267875585110874617165086304889047921961147109710556601439375787696557853696250182139654283753095430189811638546199498461956810082441186610213299421831703718419730842738271632119685209705169623175433261420397013227461178450887012510497574177354684452878648362605455781399816359998990140944611706278070686867456658572550817516998095743397418509605124956651960322217305333066032395910997788509783738425386574957468424905571925839415723474322311835819805324829262018853065156447325867802162020092923394632196780991432169614120252527151478235435007813335512889532845683183118821226107632218686033014901119759847696350603610120278643262790388273918342817139188197931084195110745491798114021816592916686557390643699524049650994694380376296157427314182764306356322685681380703786147035843486199071368604361287366112631303533788398814984060819932204759463657293989724138508912499052957676042731472701419422233107328991772788012001232188148224459160698215400626192433093502283544146549641545888736986420350917719479439989983899771085921899276662181921648802910788837315700552967471747052186651315063834196283432729217139317560074721333566187877791184543647287323961505690826427936960956966490408019570544043240673879110184048421761597054989552476751403162178699737905383466860245927203603853473036339082705708703191976843438415118112118066597634874447299204026558318340538571977710155020455325922144965237396339977600331300318469571176015824297794384909801350543576748220305107232235845022487345997655844639414154665714690402212023499385668190814275275247107788816927849099966714415118451084773205435661349909033318243041204687458363220494839958975449382258779977641953508141866073034015665136196424959561120736636276857552588274733401836569890023284610728601326322919420521156641595376265709680135283381963638236849892745367945038424126314302339517696765818103557803290587147851070336155020322533380462062235068215375310491081187025476227228550037992743299029769915829120846253624953550945849921079664939057104892709575478385436726007686270179604353632395064557905684297748160839957803721002392890125967330110298710931392594572416383885396599581688221592148390187984647909011124891174206889660739255726809782689462537892964956994833106369199498633375409124240056369262783681075148641780750737300617917561028151229449066144752013047546123986468490282790062056499446707928528058330203621071006015904031285794378157453037063008926886434404389141482736701434849885260872915384875648456098093293359600176064285255073837643546975573822274552927924706555081582751365301549870410228583122736818198624566366585134479153520164325799696624639301158098903024605129136630420527498347565197881233168472176957986664430198291836114744451565201111517581202292517789773291610294321922869968911062590993735853600196224714123798847837499507042743975197330352062287473519261861082234777664504778090038796895629752888224047635085625610886853257374868250859569114890142098065985746976635577821695429952144237954835208504487288923059045607580361725752411513373138740032071818829345143163989803770056138866985929052125230962054202077213948387837893188504542461441617233214100081620280583382710575324278032044)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [140937827840,140938352129,140938810882,42593713841115384949275560861865475,42594684465900306836864789362382340,142011307526,142012093959,142012290568,142013404681,142014453258,42918232394773811676058716882441739,42918707850803954107855503203833356,143085311501,143087146510,143085049359,143085573648,143087277585,143087539730,43242988661935772078342186262140435,144159053332,144160036373,144158725654,144159577623,144160364056,147385390617,147386439194,147386045979,147387487772,147384342046,147385456159,147385521696,147386373665,147387094562,148457952803,148461098532,148459787813,148459984423,148459918888,148457887274,500286173042031116673027566607705128597928494013077359966407910881061131163179,149531694636,149534316077,149531629103,149533660721,503904675830697251194929182353004677767050280843606023034234751872502810973746,150607009331,150605436468,150606419509,150605370935,507523178619363378887000753170748122838757868054679895218874009881555701765688,507523178619363382301915775634526174887464967864407290660467801372750096275001,42918886068220688735045050043635258,41945350216704183943947613135672891,42269611266746657269405941041075772,151544324373458365521513712977047197245,44217594224227918884573400583509566,44542112777886345611356556604085823,44866631331544772338139712624662080,45191149885203199064922868645238337,45515668438861625791706024665814594,130279922101853633253984182421229278787,44217831937731452542039522345358916,45191407408165212963735842744899141,19148456740462739700920832449975878,44867027501375695995801217406473799,156866104848038585181989455003231327816,25963197756440607443559670334101065,40242836246231619887554211526121034,44616326191921110247496147238968821621300314154824194636790653184697079371,44837182075018408337733914176419202676336876675996216348122296239909148236,26286993318058866233089087030531661,37159692081219635016118158491752014,3453613976687171534003015840367553970658874401565471028314820881281892473275586127,30830976061325863755319075576125008,3644646608061341711345616721489,32291636424574613711617968346076754,3169281252668872081673844430419,2852329912262680086762054227541,2852329916837526664636671989334,4437086614293784211702045218391,4437086614293820249297304688217,3723878398533908730527935632986,3723878398533872701730916669019,3723878398533908756916214699612,3723869935610413541557664487005,3763492480381300689683561191006,3723878398533908756920510715487,3644650234838872628229737813600,2674044787859293618926168249954,3327698894432680633322242053731,4753961791930654664802058638948,4753999269073784576075503769189,3327718239459457803828834080358,4912455596463784758257938601575,3941811461496542637806823085672,3941850147122770305940413683305,3307908780684068547398021355114,3307908780684086572792720856683,2733473164185317259833700914796,4357848779192263241168394655341,4357848780225334956889704502894,3723878398533908756920509666927,216680227991626146631373964474400740976,3446541139975180761164048897649,5051104882929962842485103203954,4575714142308998702820923479667,4753999269073820613670764811892,4753999269073820613670763239029,4575714142308998702820921644662,4575714142308998702819847902839,4753999269073820613668615755385,4912455596463820795851050587770,4952064843050818288247933376123,280485769175762097949789580204547708540,4833217762395335503453114078845,4437086614293820240499064182398,4437086614293820249297305212543,4437086614293820249295157204608,4357848780225334952491657991809,3169281252668908119269104424578,3644650234838908665829293299331,3644650234838908665829292250756,3307908780684086572792722691717,3149471793893482829642153793158,4496476307207549781085215987335,196739374353883778023249103783383537289,196739374353883778023104979797872481930,36348613544294680262278551577204363,40242836263157023597555461481076364,36348603640773628055414814773614221,305740695368295163999969028906449016462,25962722379003041012127721604519567,25962722369331634563314672255538832,20771713044615929974310198855374481,37321971173552990736608852999280274,40242836246231324739633639013783187,4753981135186526394226968139412,38944762048520955777487549300512405,38944752142582789855216093905819286,244597423605431251003163463579737822872,126832664761211449421623670115916836261316829205426231021001324699400021618868923299993241,16414829489969283978913743081716961672618579610,126832664827924882588000776534945246986384939490483671874704136586311589747254736950040220,203121971115936503625946781,35374939035030261663501614721930911,3211666669366701461346791100682493295813826209,354244615838900883189965544579389298339,303082807254490927556011996220332709540,5620457541502900817219817707998975871757129382,2896563935180329289225474785376220488996519,86968625658332802554623747839752975527575409923757,265862394982955378107340423002442962632,30506011845625926320801142173079330,353584789282056866021444330250694629185,126832664798284822614446920243604730873167756077286270797644908157831171626250661749233475,203121971115936503625946948,34238985495089327314007140776122185,1481023850745019859579198114395175669471053,886073374391403111043590286459438851384822646024968015,47488005385650867809738783000436189590894863530493219662232857285398632278,1611692281589533875474927560682097504163671,36347989610424589072672802137446232,1611692281590009245659086540274877618984793,1644360053833649465157786344317817163552602,30830976061325863755319075576911708,1481023850744702943301182916475217856698205,252563705030931376126233574522846287711,59303795131343256102683243438141650581883735514267013359347858575783466856,265862395022569459069324686621476657002,265862395022569459364706811967606888299,303082807244587407241764982834264807277,305740289611161948329642283204863235951,8511596054695097963954459095509910792471755134628036495460407815645512820954743631708777839236978,303081428020921273522829946884962129779,60517949774926568943942796818193546212193140694238764037862347637718947701,3464772800814172845415841494526847895736603237180644046092753028323191,36997413005813602061590891610773369,30830530399283615249872336041449339,265863855375867962913309200399693518716,305740289611161949215212099532488087422,789934597633484797217825727015686499771841836015422750569937672067,2504635087292160627064355110713220795864965,244591987919657472651178308204752181126,40242836263157024156074383848740743,38944762012251852933385782236813192,10986215187276069888232362810685429092005620617562406950796,163707363415856724000925370810305104239307542402959,212690516020761455292052988652118087568,1484751216796856750476003444640504124750828469446252434,38944762012252443301271329315493780,30506011840787713996916018015606677,1341079759840499971006083916684386130050996685400184726,30506011845625926573037897893189527,60517949774926568944002661752581708785911377517500655321122790976171448217,25962752094399687247816819930994586,1436853423636523942230274209226442513237515163789596571,25962752094407951443202838046873500,329669314667782341296265610299314706333,3961659608259324773984574412702,496667670253364985566040973326183631477513807560223181368307863493279527376799,38944762048520955687397962955102112,36348613544293942338457013966608290,421300392557277557733342367029970640063561760806398882364701546414,36348613619248818930129712503494577,32453915510860388548708134545561523,904041075565377960457624274094222177554637016691677108,507523178619363378887000753170748122838757868622626984247007011994021383280566,51426750325295402927474864785821459068515112946447645498152895,181246185890695916327521281874409530451962614945731,7405904491031576252068858053320437284054703612198285416389,37240900967143111301280301044537286,25962752094399687139712835882325959,2945653665003042088581688901435088437090249,200727544564406592507241439458740344780,196739374185465904093413845215984359373,93547479394389127904008908628345156108978433562577,196739374185453814540087808143394019283,34238985495089327314007143192041429,1644360048722650621809050329489009789147094,196739374185453814540087812542514370519,36997412994932088985341109347817433,24989711445502495691966087917869018,37159860451945310204367207345002461,499381547344864587913895831964919978770264215848215425412759013093448523093983,369546073282943220349425811689477052385,32453905642403350847595833979312101,34887794776707811614253416866617318,196739373710076376088194644050213836775,751327671079381300143742187551609514912241527158020072,36348613619248819002193903611189226,29856974723799896564089489206974444,180786690887019922300633359198328100846,1225163417241994066515198827903393179899891,196739373710084838716505899046529112053,36348613619248819020208301852235766,36348613619248819020188510105638903,269408099156990343750078204944663368059641247310125049,7405832655303098032860191661111268814701209764465127921658,4575714142308980684023291910140,41378651200962255605622576806565885,41378651200962255191273814338541566,957917871656090382064249314435052859149450333234796543]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 46586154048841510445122338700251075320902726851693703041757516459260077307763716719284062191895484261246849759902845727149012461270235272480742666754647833295153613562414874137204198819879831899513387176526346453908393258448911462807828020050455691185884241253759407660697741888921976637768284808726510856896567970836949686448235844676411645610695335015734965766008349107738792512234532766822990223883562521887108472716947094163506804850019195917573793978181302111568787342097781146585243287338944147720389114643238802023049309750841927252568020248811310950810621332827605828162379252880897992774937005809134895001384420954290259259393669793300837422844772863454136334759841703607340356596107935184333886629984165641473725433219026004855182563156052279582223513763227853086340298561246725612485178016411796816843249520638533094618038559677478289758376008090904386342551634080422020960022908000080160802209586596591096260811088884166623512064390371562018986337270967099405041650217977647848579324958277461152856052148818931900068774912667505006572246455081558195131162714801569673376993041060664651091905326749594768319873029559266809112604547610360397018890404304871621717137299185178956729459525599662557330056348975504403443110811282374980776237662599286811163613828351744725102285414416142759416581313914938547690256494968965592786430009805708999989609908299271558408280952440741940398418341727478505974164637748112261281577691381014952603752766084190352922542388000992728235732706195136769455607406161775600485910683523362525234338856485870288514169860335730245363995994188569536516301415813415098948840710587607956616545137651096172132177262906868460346109909806574183692494654891189887989777963171040197198653261311192960403927858906947682387294869095564723573030106777510847915714996812405617260215382757890534856422699584802959635320396188641559191261741960925531743053922723439724285025608930956119471649847440794604102120460349352794698929028617039394844012460191594583682605712209737423176553507424341211887174297988969468853955010581271843791450019841753870491139302490166024081800130782433273634755478733851840680308673531896199831941159777292934791736657390981250370685104977185659031153537392942384356589880452037461705755910520802871093210764820055514589067507455151068774398397856984821471328023420073963876324521874534400037298014321188818991660633332857519536268467071597420805182572635129123321702339585496217772169635546294576029641806971501673684628757226051059500270593640620265856462462420388471312762543949869698250691532025424246512910459837187887376478507369097035458665595847122691929687881787717108024825896069464316005332383353989547275008440747977847498983609432830292119099440969732707052406224144962196504861561100131475267726120114496573436065930143501388144591272800734626230573783369352283609985219905138820677574323276437854027321910931452319330006888881297153708183060274379611736749874860431047996290419934788491833193540957089985876421211827860291653397984605278325476563586179803407249963680635903229195969398086502723571779495141499441182374084249560701541641962359020122739856053327851761591210572029944143722825204338902218996571941162241047935357919338466149606365925384978598907295902627872676796912912088909262100040043295435317790191723504494343039863334890197116186926641547199505973185962325922588773494452279021039369138351682751891436615218002114551678032061953286830814112978812750281355429564808146247376222908730338427812613215571755214372438858474701089360116980796531688178123583205925858010829749446974726096483148462651792318263667384902483023425504721387692022278046365778967835077594861948265794419926527135076026688751809712522734199964094247130145523245291670247263854633836714565849440812347630097667542144233002671061585892302780661360688294700774804019474873926077638061379483028294152226082)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [957917871656090382064249314435052416427592565279463425,305741587804222453913786439643521488904,341258444614200906683808091031364788934652587824748554,24016036887872780005138174390310924,168821191800840131848027118312841203506587338119183,44616326191921110247496144681117910727944948505313657864333286623011051537,29856826164950110480508988338771989,38944762048520955777467757552998423,16414829489969283978913743081716961676645406745,196739374353872897543190533140078794778,30506011845625926573037906215737384,3724022260706406842602706704536,36348613544294680244259755021211807,36997412993724048717548217946085632,30830530399284353209722672281721089,25962752021863252519134941309999363,134470283546630348015702813886870229444198434117895,36348613544294532688325962169227529,29856974723799896564157659196332299,3437806269919253109940894230692900158691847583346611822840855875098894,40242836246231619437187652528806160,24016036887872780095223363494254865,231612340983570881978758081981379497544268522690186608559930193493322589870380,3437806269316651343343772877364664374063911607400785700172308561860910,4119803011463457994859032272840697716065320840036664580406,4912455596463820727671933409636,24016036887874255834744861137049957,2572472060214930965501341175270223850515618868880210425363403247294832757143755113823938973257525551323600800716058368511]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 229915070454050588783740817068400671841418846265170740703973303766903069892062609161448274373096628198371019008902128622312696216932559984696360201059474559511179865857347036203003882234360756825365679172438974427133590597857221000467094083510588607068702135519463187990497596935407673929673918617660153374353156963185120296689578094804173692354929573343010606474394413000182035514679182425758658983073596365164755016291085424430035364078435593204521755578279361742967877840894621672383338172692500009452188297607691218047653497132026487070300972615862309395656204570049412295861983633285927882776647243812038670840600144000885783204300217855763798771292101657021486929650377718443041722733147072383593848734904422741459928579322247373264548359594378756541806193361546494832253598349228767393882279398644017668659415715987978653835662643270006442036985979233329386435252814790357538932764062373436979748087677578081937760158212905997378901933641337139531393823694001570276369392335153006499845168097265103060215934758145647266719190753186197090071369886939121816261077619159226573831879973538885592228028789328490654491041247720694958688003369855792638137726534101702188665998460583435162785281903525070247949937078579886431637664468261856375028293607806096378324660318774311338147741221860982580235652007486149309433307397644364661664646344218191274346518963627562887868098371960341638343640504716824205127411247735278175042977527244080500321903417478819219782316770295596961305058524889014034264244679010374574728407843332524585244299947719447065437941500334546399019791451369875444281373406029965582974917883963642181614505153092466725901759546414720842486522330303991070968364733935361237488122731257332471632857386720748397619146745351039732694088936922695754215258366289353246538758883847642901577515385747479949191703079619764058447766652476220660977682397708567360632338592434312762341687710814594929016733251803462798167492678618170167743954458483190382174703404695051977936277229839397465509423438929136525579430129571282663513861976284799435705445159642521600171344307825478420425169083055301032745642859121281882076104732450244915226127065993332828272647851172340615987340906219543849695262487179387410662362163029622867639822061390356799989079858920857982137690795253001119713584576689396971705032979108106362568021907237360088062038133981793800258846812974278730334165387503555888504131774452587799888798546601664416237202889954665881370643504881345471025985101048696072186972230290870656129516849939537022470869226222238070360896049636516395993341697480864149807029150829994653274778864333297915815860265273491635775064519427682624176070220973974664943633777177451394062762970086162468979576159567999558255028577675737720225183337525946092257480853413170934287071238897666300067193576427750609490166907522639585160061864545304170022971494221304339484586823769836398575968)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [7405904491031576252076168807356683905869720096812801923590,113561279004,40242836246230734317731287641004579,36348613544294975356125141701499428,40242836263157024156074383580240503,30506011845625926320798943149824633,38944762012251852897356984680979066,15482503024420169034663478751982871094262059006278315000378897273324578196198999038645,43163374320168316665386566115465910,23366871025125746707152700604684984,200732819238771281090624943554426346172,13070008007877329390585916222886971994437736606207309879998,38944762012252443247225932884712127,88431287059663199562113333663126607758584455469760,1039013189723933127415002812638572464028259584100038994611827761029959329970233894808183020226,45191734244891750474188994245794501,19148842992262549350840910433327815,2814859607507293618933214021940750292458184,446096283949101959950211787,13630809339457348391521168549583566,138253991962742876746046859520825105104,126832664827926692612552465057960366428669809917938022006784411403209956833061168137804497,19148843016445345784024781799430868,2896598499083710626215280129799022164875990,116933333942393845466827308889964501684876515515095,34059303970814564989479272124106356537262634443603768519520652671142046023041318034136,86177520345,13202955910313004274641874648840216295363582683,343615741612568149783125404800753408733,289791500535351403996074101564446776031,180791640716103037802978328794078911201,34238985495088146722386423364819682,196739373700172854888413843121997650660,3644641772358171363418626857704,269415772397458143863466829732639541073837354066746093,186104251986539796595883853344057596655,29856945013239396436858044321012464,12163081962518817783149456122192284835645991449880456338164,204715715923878005484186006542571313909,200727545634048443732645679314963471095,303083537579696611560004540344373091067,157129178440825475785569305188822543174088672090877,30506011845625926573000522282572543,206045106109543777319787973784808135425,627198254804636720206680161527089017038054941562291736497904923905265306285343353204865998323810616580868,30506011845625926572996116450417414,29856945013238510993142506262534919,40242836263157024156074392170273544,5877887139399834095167569058277640282284994991622369881217373697219340,30506011845625926320801133582129934,29856974738307892383735677410908944,329669314667782341296247521126498343698,196739373700178900403081743590612310804,25962752021863695313034909334674197,76562286963456630884604511905162233525153191108678190490466898767368714833918685524679300121119267607,44045678570476938492506962804508021920588115523747318209905112195098939840654681363136917083412769594473395595977441941756700,354244615769565360657607717522465987358,4600125158752581692246546668872959126910394348290292069346064449119735906438203495340790086142603840074379935149994810160,1644360053833817841928238240636792017689393,7405904491031576252048251611940966137172410672213540477747,627198254804636720206680161527089017038054941562291736497904968506755703346589636276302579649330647505716,25453479448251196646984344766319980384293231054665595521232756707018196355465135597206694754475686162737161238175452852493110,196739780467530425495439910442933427000,196739374185465904240951760211743480633,29856974738307892383735682780535611,3723869935610413561348873788223,31072737647332144501893215808688471291415524644127695040206768860893460801513503487738358864737907669356358098257107121969989,196739373710084838716505899048676596551,627198254804636720206680161527089017038054941562291736497904923905265306285442404124782479599719766137673,3763488853013491957046961412938,25962752021862366931282223063636812,196739374353872896067342901056752884559,353584464743682867896637870471059151696,1377018814961397298710094143134070100016189727008234321,11280538132163766671033091220603819863560642821651993860947,30506011845625926320798934558874452,196739373700169228110954999234473532245,3644650234838872628229469379415,29856974723800044570455812294875992,1611692281590009245660119557938603012365146,1644360048722452538103547617197176958425948,353584951580955029456525739244800514910,196739373710076375793046743273470860128,22068856289649154070303106226592612,29856974738307892383735677411695462,4437085412451604391172205091687,40242836263157024156127160138373993,206045106139284562441307294615890336619,252563705030939839788697532302248221548,25962752089563983933305310782462829,25963197680277837977869680838187887,40242836263157024156133766066609008,627198254804636720206680161527089017038054941562291736497904968506755703265459997861695861924744623397747,305741506674584039602324779197553580917,24989711416483701102559725712350071,196739374185455022285189681470086093689,627198254804636720206680161527089017038054941562291736497904968506755703346589630230935575784441788865404,196739373710084838273784041277499874173,40242836263157023633650230003932030,180789044280397931634582743388680100736,25962722379003041012121123461012353,196739373680365814850197616675891977091,40242836246230733993472114470329220,196739373700171646552944082047056747397,25962752079892577412450068075027334,13732644744761057487684877235055609299272695569891447610250,3723869935315211557992236620685,37321971167507476194809173950995343,11280538133259982205459231384879482356524236259778277809040,29856974733472189069193388112518033,305741993452420571576293064305409399701,29856974723800044570455812831878040,126832664798284822614446920243604730873167756077286270797644908157831171626250661749234585,359053624936848659371367324,41468604950067456088993,455767690506018993347861412,2703702151933648721566110948261,4912455596463262281318677257126,196739374185455022285189657278682405799,285799435458380908067667400713003309993,196739373700178900107861774218004011948,196739374185451395507730837582561975213,1611692281590009244450013146703256426388399,24016036887872484803189796556544944,206045106109574001498440136028421135281,627198254804636720206680161527089017038054941562291736497904968555759023937349803359769117037762434931635,30506011840789485334709255087102900,163706025371166080703984609698564168187927975173047,204715715923878001794891252588375317432,137591650000795752552077934511058852794,29857420400348812579478538015906747,7258713083014374285680392011979011072027493879622559898571,99639967481854775206109203851665576117731502256989027680394188,22068687851210498055109441380162509,610666909503401619959063608761718060942504223060532178,1137511577891686624730932940520992638815472457087589331,419648862252045513168869560780386578433844237795916292029189757924,51226667755376649556746772553278826893541161839382794840349671,28272990826261791143520263723379199102274851322247820487812831874695076855,1393956766192530532548793933654884825340922,2986071227425027313056209937016257307821243504752256724682302801318390477804072285206882837964747914923122631115137981436,28272990826266009429479160455351949885410781264488023550369366632446073855]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 8225534160231276845054486303399614452609172472222289336818935873866987999998197034638499699649951175201204207600653210418589366970807572496539725295820674918364547720962597890761399139384004820798316739475835207404241182056186375595023286759292731952228694976116465139847102893805478341789634260878210019850172637107238865045742913936776164862398273801353992517230809331804798783175811794849673140772947878796015851310229818734808858907776180602349899087901918529062672242828777693702691663659584325856538220123988278589693629055368990940014077486706411559920292917258486981963158804103570152231871549278509372461196283254376431934673572827171828663726080594158337172558224999386676512425384646927022970705995190384631574719406328141614572781922569626013334468767134252177540995195490863157256348538254248608456408100877295792933652059102729316991156691541518440894029805990749050422638341676786893923256898093915120507568792373811514705715202064711775927000307029988778328132671464892812196864134514112542967687761600416947296039212059913725137276005898700832846893112427163103959404214672796676607116838065900239837119990637624131943518362009155856228378915562174953622507466381838362629483666958361372839241260590844475302388516742002247281438878774356428559643374639466557274802448937447024289588839066989670591922140874089879053295379630467416424971871158443515733786289565141576598338269697958623281701517886276971611098224519512315456323080641203609405309328164013472512207728864749531558853737378215257536748265587378966154756105636081650962396223132988065210808747533020837747818210923668539604803419145423313124877815700637698220951173856853588868937024066221621577311157620327987116011895799029808715960634169056574344241070936212563484931138826437756126972960100509968804535385080281447594369879505781666492464011119159837551912095700240305291529208407309763276529229076494725135246799598093269098886216094921765742409424406896102377414120164569958524963768935069660187409590232133334602167404879547820605447930750460867058895304563170351256445246378269187412496058519432592022980752929205055218354927494114124717147990988890981019344766964313899068820348500990066071328539357103166189205765056347958520404678377621419126879002962034781296939969965112261649168893689934309141795199730906562860830897561816300272260862334190483169165637438459407907054017082269868453991014173532083212165698330941262491684660175742848917206800594220815216957949886914392638038119442294774849997239545948708308490629684563599840725335031379403741071847116924168464336422502390671769434878514431166158852472808905495600943128715269014517166552761656216652559603586172760375634110430478136049382911818110723910458777019889036535469078502330140554393962798329199756863912153984238517779148902165910065518421384543883453212763008858339443884945805400973947534244919033278046685689267971008356240065317305596895810433077051181037161531852967045467125910204491668791976655268284460156582542695601304487440148339690696957327051551525648148242384887814696047602609398949764971047631020720327682496429409491153883022514911642514309701100730925632902625750882839668029513817889842132468087152116647797236582204207962398438075279400255223408633295332466292924929173764271247126794607604559759394620011179331394801492445164236512411941798353595778321615748)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [22124778551110341348594926967725187027143400463,30506011840789485172573072236780579,38944762012252443247195142530571321,38944762012252443193167342312889402,364510647879031654425806877077179847146147888763703213462194798362661733378230632288141579861325812534834588157058109,19898851687610199213848124329629715363907207191542508264482347779638421134558865387802445940434586599273934051450451711611781312090840129,4912455596463820795849171541151,163707363415856724000925370810305104028201040452768,2700778631646068291820592459300206359780515,1039013189845401805321212092228916379060194329459527646235481670928913476344757063081529547940,36348613544294975410161736666750118,15482503022608819509475545668446879426430277002615506716430825768969729201522085371050,30505942510102213065038216379014316,204715715923878001794837172006498737325,41378651200961074599653096927501486,1611692281590177674412758276099764379720882,2901971892952276043554826052449351789288653,30114332380212926560115583438867332644646817924828318505969805724672282044282679336202,1039013189845401805321212092238789406404121565712457461330825773958809891538558542261621202332,627198254804636720206680161527089017038087852858690739664647939184775447606547431841431467281318041198019,831375752962594438711934018200937111399526179231558215911628617823002896459662947925685169283999906854351620190603857298183142789446962517206992643715866111]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1061488928882334677334356138178605078236004722597200064449589011313738225775959278811422767606569197645567981380615409149382026707963499022002439086612069398659053315163483276917663624642919801926520810440945020698006871372259385646850951927540170873194677293225229401286007719853443656885091966160227981016166902798469450855461876667359710270084469886447489258910250657765480896114983638715630501673510514215170405963882257127207126819205148989074268297763126283450209380859701144306611074102662408055591924411450270686231860467567793696327395358901175475334816269671288356426546975865956799892493705127389586587453041698049674823327338423158710364788689661683521883236417122963377091780347386823671536869673795526373567245275904899340021746101371915533727998291498047852481481652881498843304324879625960007565815929459006574195463612799640847113030467106810947177305676006332264795247484522714998195273118660900171561923521500090793716031569564419015567256291930916668325885577978283192632326797978467297184005636091324412837713453410644143856517389643487598621627781295395584171684020167255528527348599722836823243439631275880245708674858946623849182934664332095217483239575232253500770630575986586114715783354367840242333747582779760202575720681725698444346977475185944804986071017560435983435085259709137526098708856134258924707882885588311544131207595870174428990706321308573684682413381400146799921954554628783858849960384076704686667963389140434172894025710426580985207405071817744799764316690118003228826202153116894283032409369276856885412389308773348852876732880820248898433475200591095860658515880696413736396094577140758417396994628900553108672651295502336368195570673001933673247392019945095201219080871654002486455236623813619226847186442449984753373027161647494631593495602983640485249542786758475754838534407961642026328070640730180862062740676797876884428255055285851012003156784583770794174645584302247462476860622030829284674246284335130757545531738289643234900844329388402980061887669104760265957686562289700245867688527514475427924754199537454119500064185124819173441680124462039391709527911427800574818358022690806079766065209344632806296905622229103185158096480215694461832674493679441601654389173112509032239106509530654458420246119392232691800384930275330785402298080471510309973197786682528399519486711856559322941299770784442845745871654619352609582417773619842278209327678728783012645350790382299169117666024218215951923096907629537939982074161816083074829955741483932516789519864768670512216997928414913717775463661805488694424620890805280439162507410368341240856714129300908522045218154141166993842369262571871076950913518867661314993587105188646583483308108033346929736172542748193193547024934300784480248490668964539318200096451202702069101992242773312077546533240377424033881952745641919143901)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [27341341819169328790467227894783526,5308422302316066243667432840744,1206060580414118050455877207737654478133766083282807549205531405758740218224525816614835297836,14553057734112743095694914388573536541966964094430326730557046316836510638458596081387512085782063,196739373710075166867227124246249709106,30506011840789780482614431218179636,18056804426209699105169152326789807128953336495199321631992829272379315362402899700325360480984630,957917871879315610108922875606253559101967573994184247,303082807343626238195071916825347628601,3169277634155644630609611988539,196739374353872899018948064637916290621,2341300881777161219535163002560616954568254,27748455833809861944499745350950464,40242836246231324739686415571918402,38944762048523317050800976669187652,3644646608061341673967591005771,5051103672675887553964964519502,40242826342710420034693485685022288,38944752108732128964166139625086546,2874765256281948936106044741713923188006489,265862475835275876673440246468148993630,30505982130226771129770626296585824,3723874771756197643273661881955,134471353617613855778234573203020751582615065337450,354244615838900884223001227105633672811,38944771952041270060529748760600172,4753998060147964961446329065069,18724891117357959791076135572711212584068059882661830045341833208800014399856656672127725091692146,216672439516622949071969156922716823210,1287211000938231860638403124289886978999019771121835692,32300702005673331507309999621230496557669352534646670679212539186934333820710129311411,1125550649918735085047963709301205781567939051468234463,904041075565377960455108869058823410747661837083615058,15482503024420169075149473884968870276951158847071729605880324082129874372293765996403,30505982130228837633523022038736756,2918342006501010074058212544765454460198773,297767842768886324823232579614715322239,30505942510100884917547477791121280,5449923915134233737512195524990997051524078919805180138219149584565399435243047010986914866486661440761601931,2814900154965600207172963535608499517071244,1005799587227802531683960924766967008064160680210866061,13247584645232411431826389220323778929438597019,2814859607507362968965365026380577339711388,108524258173145935311373692187889221404084943298475,206045106139284562441289262626000117676,305741587804222453913786512211288924077,38944762031595994212790955485962158,359057019408000589192339377,4090933635849130699253317318326414121389701066804675135056669575304507136897621939,665273915421659391786156680296752569766122915015280778591204783223140165075601977812458694501872707936186,359054658098656165780103104,493049167464698857873969423467104639611516682294726133234714910420359561256898,1030352308396678145750697526672746645806735640165325197474283220527291304204318150129773569484024514191299,265862476172035466043487901105787510726,4536115777825355249546074103751,54455112777958980427720,37159692092101738334143883918811081,421583737388570743896852519576117428058944629097347537636086533359604403183562,21905774902143333542426947486851019,32291319492581300620417374741438412,23853123972658047252902510973788109,23853123972658047144816119916896206,36835133924361464179372770690441167,24016036908433078317917861574877136,3169277632975053047279622987729,41945072953197184699051411765305298,3644650234838854561045811732435,4437086614293694133112160034772,3644646608061449760358647898069,3169277634155644652601455583190,196739780467530425347865957849767321559,3169281252668745956693143199704,3644646608061449813135206031321,3644650234838854558846250688474,627198254804636720206680161527089017038054941562291736497904968506755703346589636276302579653731378372571,627198254804636720206680161527089017038054941562291736497904968506755703346589636276302543620533628542940,627198254804636720206680161527089017038054941562291736497904968506755703346589630230935575784439372947421,627198254804636720206680161527089017038054941562291736497904433267082232412173124060298648689379255623646,29856974723800044120025480812863455,3723874771756197649870732566496,5239044458524485725745940963297,32453905642403350847595833983246306,5556111869978225804651614347235,5516497788721093635854842372068,5120204632899912386988392816613,5437269626206829298261298421734,5476883707463961467058070396903,5199469065255124809470332510184,5397684562711358952885683888105,5159825966236114629073905524714,22068687852418981315028874801881067,24502874092334789106400322591858668,15482503030752770094305720832270552542562232655998293701960433720861949487879258808301,25962752021863695313028312264908782,2693952182761000181303219724271,24016036828634381700241429459345392,29856905399157844589160423312760817,3723869935315211555790528487410,13247584645229733836846057142770467518093041651,4437085410090421160731156127732,4912454387537965128235332673525,265863855375866753692341680591165988854,15903310803448929840574241018224631,2700778631646068283358111721997798110306296,204715715923878000761675388690687991801,16414829489969284127477428128339126327112671226,41657524977319446616675792362226858838780171886587,126832664761222305592651710527169490237824656262211791334451630977848754672021503282159612,13202955910313004274641874501230234908668207101,1377018814961397311337922372282001047773227418799972350,11280538132163766671033091220603794473461703446645128142847]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 451909466921985471110465482175615039130086159314150355681228995672783779804535221574740969741622859692700602144118617995188117030035883090578857338785553278065426706512735467293358961130192258872501068332457182834114656135702907082081910183771570045705323513635562007039683901449985610207166319083898590429709219351574056133419998019336993337522754759885480569424612544945098754080875678556063965718689720194584817460127307296287891931677168392136228581977951288181917211209719408060725132510668486473533775407296892230073366841461695478502377009636157194304878125011123909327718646780595014956429425570083467125706941499416327028700341653122916078658414928705045586025683458988439738936238058771549908300332589616952146119283390333895155180161094680729777782585419106561679791687667295073956402016978291988217138293468471786497224849318819394043734739307952700450863400955840537646117613011962408005118778030872714642294602464967585549791907829220018730101147692248514437898732428287837562661421808529772080814717735751786957946625514813316974458722951618835849361747021421144300719024817494172332779341747982743478122863487449668837287215445443750437542415469729828804802583738117960760524183995066938273813005916956719875577482104148852158160032583265370583587125422662549596438499088274465430903805278806948016371366374575311338247888719298749727288255862865183046947599515337158216308811967068651659962945667746927897193525912068419819812378293005127809383059536279404369577342893786078198604024864053181253879221014501934317155915185074501079260749362927975228388298788627357144967428146251663966941365467870801934953742613278326721890362779930348263888895095774447865335209604846309514768364240787924613158832560375142741926168672621482826288714184932926719776850768151689989926300204629619776695224350906365882427938059196432006165593352577198408897525133566929053536572591406125900392260765507045499650410810538796113576165033081296530170971201220976206315085067762229022810845780009039492697331461615823066630910085654523863031532664433588397764653446565645224824093145718286261165269679385305461868955199014072373977982270354761222193038388091360668619978054917279254229332512058694394773533460395340759717116696954655547237745583015120833215043397412486980108937422196418288939434168036429758975692251927505444983264301396486530041022508549575370994631621137363711664741537805616494994290295802939754982608386075187666418617081102836067496521693079598002821197293983375054452466807864386949806183631653739952266012250705140254493089796262632188286498575652093949438573229098599728170373581002107155133631721809161195527807441625338572449137134179101546374223331040352495970588819820647886512112812542251077116007141221756460446279623183929308418426969368225143706035797021119830316052362250971554608340749133169489612509178590535976735456042630995702629815586225215638796585173224956183285630246648078333744902020026745445941498996624449251809131877448225360813306321821707187951108143317597043515722808332397691812759725712617419615678027209540245373347125346043107559202428057969742976388335209963428216879121298270435822674315115615177266376600624359178283547292472518687377408368901902079087529854239420)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [44495928696170856253150253549460430559832505952600489924584325972004606125272293980486032697915748585047559610369,116933333969643018812124374463653944861820362956802,110356576607101801813367781867384436560106065502211,904041075565377960457624274086967294291218753441439749,32886730854124797821054468377034102546341315059719,2285681198112054602051869080400149271586626702056040247501452458061726839253145252089102344200,904032306555553959089378686600246694100966922827079690,43829788191502278696974,55635704398676391731215,330041766593454182076882960,41945072953197184699051416328708113,42594050639391266902549403782979602,42269294315407874408901713030389779,126832664798284822614446923536020431255736916278299295743274688276112636171461759870607380,14274088616014873714212317979731992635019403285,204621648596380969407063619046824943100202048364567,463019872417034871904450890551335681846969196857924685481291545344790625569496323501402856251824368194240397705322520,883690587417443010141411715751191153053456997543196120488156962841,4753999269073820613670762749979,312392677037759477418690172661992726556,5138008103359584011933123883229913227575746081278293905390837137033368591369283506361142797594930509552656417,665273915421659391786642555023757479394022255265296553462327892997072974808227404650661120286916691992622,37159692092102476203906832300875823,37484250253795317373506799905513521,4009416005026060079574573361475582028767570674191119400390181648257703222286131256,5449923915134233737512195524990997051524078919805180138219149584654651419357760194379782232518514005243961410,194748973863375448036139131111322816559114432389187,2814891514334511269740126776966551379714116,309405621601275018423744031834766581426106224663329696858245243766698917601362,36348613582981044467807019990556755,1252389994361004062564640208081472282796118,24096740695467087333124574486208600,388070205934956382462779483,980124882026183578412880335027730003828835,30506011840789337598651277476896871,68034618828902569910376,5279133646005376947520297607275,627198254804636720206680161527089017038054941562291736497904968506755703103200721032482462482378556285038,7493747368080310910407089775625754896253591668,2901971893439123215611988925883110001844368,36348465030176330114072247071154391,25962752021863399894898354881601795,68035915874390269927684,122778269925268863730902738883275895556554373734662,126832664879801548590748792614168376349956345822940617050158169831090081915671009931927819,99063210252,4009416005026060092738609820045230366007324134649923440252068573326342129075003661,4565833596455534838465156260110,25962682755250377395092883033858326,1878274002845172221564238887931382908169496966959306622883107279903447382870691805877944557894,16554938541577748509902753211105709472508883982707067204130265655181158308587872566450898679734599,126832664776050026057476003496620201454055257400436807823524332652575126704382203326996808,111665537269694703665118419022954897739,126048834611672275673532374793698484321076049513309568405870619194126145784734508941257609976198832465,126832664776050024731963217936243680046104808688366645767872753632459827570541949528154450,82955772243,1039013189845401813462843420644312690311620669355396768188511914215082957904210280043509817684,147926181221438876797564452472383634789770682692060184972069753595492718998975153514533723467835515224,42090562382721712225756150851419449160300511897831783672961740816444151577117275959389603857021190301835820376409,126832664776050025615845123724043800262439051879844967988076289797881471425743417229025626,1039013190695334286055414190021182472770801259671152006197756343213433393669331824310631899483,126832664776050026941142181987834951288680179527555972642731035321130933451834689859985756,126832664776050026940899496392698384539881934733982886984064156423731136790068833770643805,126832664776050026941061302147833499369296178482294913750710123887863311734391379029238110,126832664776050025615764197808910088303569477780724136036796068896456946031161825499914591,126832664879810595068792020612571089149429673279302625291534757264988358884471232188752224,1039013190695334286055414109095267339058842390097052885365805062992531969143937242718902788449,15482503024420169142549340552845469763618696564620806289973185138481305575052791619938,126832664776050025615764197808910088303569477780724136036796068896456946031161825499914595,125775428271074399183126646861475861731719800920635182618387867395954008948623606666728726202257875300,1030352308396678145750697615606498934248572922128321574068878697519261557947473233872547661811679005614437,1039013189845401818891260252218716378627063202159025076078637786710268677037323773299449241958,1039013189845401820700069907819058650658039399708952942907164350479608219411211321315764052327,1039013190331083868762869079420792732898913963154077685021740400217320269392377107852273230184,126832664776050024731963217936243680034129264272077227256111760113182604507481238271009129,126832664776050024731963217936645488137907605292693161726983373259751825388252961485988202,1030352308396678145750697615601071180065573725467841684146596451838639527416271332433198087561308077662571,1030352308396678145750697615606499044743914337445218772511640031669217873849309649655083975614825612026220,126832664850160583218461742321922943800642525874624679843089170335634751279444976430326125,126832664850166010972644741518583423690564808120305301873620372237074100853695347358277998,126832664776050024732286745526383622232327008874178846152952235115304236976337549835477359,126832664790873224056382108160179028019281195911404460074849648140153032573349858533024112,135618089923703613646759004222647537943926389469202008344962860616540938590481096439492094095100322161,895967623865973225473573257431908028134314003079013481222283908327838822537777874597025135129452553019762,895967623866030263477014282798408905433456236104858255618853226498816639017129073499176093457203769483635,15353445833871386619033109773318894847363727323373427934353229875129217610472463101623875655541108,15353445833871933009485864098747186119719138817821924269494090792708220828192320363365175996293493,1030352308396678145750697615600166001918651832639625174716861287625149106804630197972606514325206035702134,895967623865973225473937693118352935682912903492877794585964147588442298364180549714916151203236474364279,8808065092665079303205301882297595324228976315416878783554929691598927812635779719102887125603785907783180664,125775428271074399183126646861365366378785952122188297561968933161736653577328673070979864012211200377,124681802908685379958576310247386504486117962892713964382793266844200414845306567429596654631146070394,150928811606079036313417826832892590953950055321274204293286588577573075597229307724288015923910123899,895967623865973225473937693118352935682912903492877794584137002921945920594402598570437027668109192962428,135618089923703613646840523665372623955044386388637042315150631922029043076389609159783078710881657213,135618089923703613646796059503105494540939253457403040677714606457042933784698217710361681766283059582,135618089923703613646759004223310456077462474878122410098117216524300499019586706839067592464701432191,8511596055689562289316114545530919911531977557286140928953502658007535033919274950824118139855232,1021393329427987301754968827260492047158027389237086337348666405448421609215039117462174672706596732248449,4991224191936219435190031345930579663364900731578288794214616896648670381392666340834524343891183527855759746,69149497586994179975320632209829503335533399457520602957500131921589329748277092045464725570354624966323058352515,8441100779662375485268631861551453043888354388119261004777005575274263044046303467365034235744145721799057796,1030352308396674071678744946634327059992245261933999664355321681958752797657128714523408861943351149175173,1030352308396678145750697615605594308551406389351574925748498323239157886192272916965989399436617184289158,1110983392654980002994553319449440874184027927074879309741373226258984567123594574900502946616565169234311,1034831797881041902315717852932463693293836278742925151599322936310331133831161840271419674773797302542728,135618089923703613646759004223310456075816970320801204055962247341743148514603970973434012601352823177,69149497586994180075453172662527501392145115716971995842146112280632092084547211973928692741521204095474139767178,125775428271081361829890253963853118515776619017004207034135607963269851301381402092598817737414910347,125775428271078875213708205030090201896792639809808919899894547195777805652668807221851694164835672460,7339766774710052663082497582032957942825610741920763436306735082411317218654624716538680560902486868078207373,5457586698660699676405125063586135417881874126327221318504012778623583577883603055553911284398980446292834628806910255502,8825953877871919383940332777459189875197276413158183522356271813189269363983479075564143418452089357211902351,7339766774710519918403701004706802358456414965549988197248682385582840395464825976105297146022376816527909264,1075147203240254600321609776440478787960336641303582807763731913015645501097354161832683013126857515180433,131243588474137588948081533509767882508875932757323040388915169005925390262924082892814591668607099282,567673634967783551084038255108145516039391774590280292830640401425430650319682596710108601221060682914175840531096063]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 866178420784986160425397543788763757562920463084956751199275872516415252959682177480322644762883087936552390971156230967305028845006065097187736521171030561665343393064527265653549896257309932892963435125809970786361692432195960850676262640336283751075702904181182871288680432041076424325048058723588692009928691490760759424774683938246796754523035262547109243374277736891577724999624737943416548443702697122801621264983213493567664209794182951509674186875203849119707695846004043271574161165117314612609649960246021987033959293904229766531841054970195407446245553365182333519662822877939458438590400951235564335659591571521336406681967241321585807090840421745284203139999141456872183001157852414257250090587281563889540667940192342633038245461636052140212842855647575632937713595598823909405960167701991747468183806348924186578965947968851388001580594781889048679977030692020601521043815770577143105481938744874897553464644806700991992136275623465503991467689766944458589137890637490929052136370368769331021311328253452716122048091742184776093271972031700466556725355147310061940166102831088137567893462610692845706074825598958228280149448108475445969182986395090089566116520185248213508690688022618380717609305293317152304819242199311761937640935279304323481280253926281190719600753948295641884895941165507854581114409364369788405840741929747627562513348858722399531323537765976186974274906884131285509306901581893677482632767243328204608111686535496547606361769025037437830215797723424919163303882183890565357169209330635063181816252627647293307564713250224307610411303447283023883972644949632273161685400138835439534816089591220634495481894308330994352304808365034321836437109405918536326546076993528410368408080020773111107005773876589909294092387630283316478207880793211579484412477978179265266764513044432499507744906577055837155614621665317538842780788596240879093854777162703421488921312962002423377461151911459875512853758852480760082480472942508563901725588455820641027035137952328046319242114523921555844686134488563685566237604794596705295656283729246369304437560785445404047296737838646291647491517823349474412593115641116846471035745658315623696778432455152129973275644784589565033408713770776489949076909647353218632610384207678747592909466609740484456508252147401149942046432423081527213221706607272198157246939778809221903036759724747997112061618727426629813015365715789832798109890767303025582542636241699979638941903649603671747242994930252708735281675649954656807583385057918082933472184525341111317874304510014242971373500441569537220168723270309841865415938501319648749256951521755740020252865589354720811830050727974643046143904585569569589353329690735749153985588257847527937515119813711173039604304310496911172210747083942253673449584640315129304751103184994554298381146287818677673868177325967842076296544216703427665949183280313643027929660909061218482316629024122346688971844542025204030138085455062613263783711387547565119192020967339347449956263674683073843076187902818659661055512591168811565471544163047589116336567899666154867325770389489844664429396543660814496949898001686744127769905642242841879585864427417220001811678452309533636631607036836551537524042576074544880246772434809627276857146493766166622155043912453250875048716074830539772853606937458499498673892257346)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8459444289100811665081972677087817388062278612003864281114005893890756157650554397006497732088937301839815178,758628828230412366268539676931054898000824054080754744659054862868,124681802908685379958576308437582889519394030584463670290584739774177969547706825251627526752022143622,2177945402042579981707936028535229224821384,38944762048520955777494148786430601,229281494487936062202665879874436390157404547576583576055865796414972836127346764812493497,126048868002777936477629306979781290540653489311554222147847921828461339970502385154147583207086859063,661284213315182939662926458335371649594730422768127667857806535847041274652894176271265173716870724301471377828979569,1032592326678756855624739282772035068805335265810860857943757184198771681010004895116648300365611016496094,2918344665281549917781324835132487509287903,15386820631308318631504948569446263401238052010174022096111909035042697126640437360454847056749543,20563296211804505208527195967458890317582935022,1229689590450466052846632305450480449393089217672211912418930947834762845949246517170320167466185317786607,3980010265304789675425470282712475640631741466341399466631319716696106678536479743]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3211943750988565320587247848956076529932192295131040861593406208049271819427413648969455811841849461034498116566720141470791409985880229505609296835617725314950216237030760105198788221624650015171008979515792326447086380601811311413161256873903131654876122346620399895631524601594146968279888418878227891767457031163751450986397219608527420081331238466149590589091427018489495458895649029125707596804301539668492010358352385273544838904801105844817511086306518920199510875619739574262269342732978401923904480523162548194018633831141880624664970715964334006020204587418578871732176100634434168839292586356521024905567429759413814437343044366730180528734700014615958654442467501299015213448458348207081169136320920681255736387439382253432644311346581677464445320432362091468525690764397338168522694370688138258765644832597701192099018092006330336750557125595233794718687409115466158129954251552431076237494476892571271950230407125965725274118222940846024228028762740107888504885406763867191812803254523088856114418037407234247708948744194036905060389381533328883053675805049680861555978266794477438940114497591226552718529727577627144235276015317134230745940050225049103451927333191088428402737597836368214903907434852634436251126618948833537349498746302828568582303004738843085428063881949538628066803604027405141078113068339008418180923047806028766482764288603873333049681106302264818022249252323443818733901851289713507413546968447659071155682526097626092281905257717695275968747114584497587695347793333857155461958345853635307132554788722408020901352434208202991767757168709765736166649167723336221443117780676901529225111057809851017058667161721792435116045542565452611361068351388300581693393684304216382875599221802191447969953369644576906163303194056601077225940837591447743928907431546840273640853771024843338019906239099164443668750419173003417248407436482593023499627709388365495333426751548510693816619836480034774514100073871939661884635857925155021343667392553991113122439094978736739235511759544483540815340315436116173703198434005053680061953821672498362493922114404019050429401307822226155306612709867504180193311020913709440454608732383678672327159089852540783568236648270293202660151976213568453652798125065921964905250926863937402662788096499839242536139229140292805581720412042328281463809996384957747443916623832696625408099568512277896512684266222525334209902093514622047016005655046523650165801046069160456038602545171330754909475224744364606872759763250496473993943068693260257673836302150571178532669447407544992411031410791916028048972741893541040159390848908659397811371452204398159307419653484954159448737121998595107880211612621369082621821393496200093857918221775898186386425464853769487172552485771286912535390776856024187947063456700488220562119937503940869522907843976677691497469)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [41378651200961074887916458428048421,36997413005813602061590875504649254,2510060994916229661596928086083300108313645,150108592584285406841629899291992373259854247848668607086961307526942201363784105125617078832684180526,21905774922697433659117078279463983,40242826342711010330506043954996277,126048834611679238320436799552145638743866552354060923545619026252883441555183304096378492561351877739,4009416005026060069700139309163649927432192313998932659958771642067235302559622282,30343732759337937568186120579785877,2814859607020515796908202152946818590287012,196739374185455022727983607828269147393,306417559921789638033108734340501316928,44378032336719358774537685800703091674388331780635008858339228430783682562499717481553974705602881587203818945081702187378128,229288415275529102445145421804991649580361574895226617513741702379285938422945831410836950,306402307212987555738287617718426936797,45515836843439585256530110211859934,30506011840789780320482649636120031,329669233399483760924227053562556229092,2510076945733308719002009613463812477593062,194387434737612861030036070161658319362414793205225,69297290637808579883118977000809488653436294942388794955461904560524052341185916166509456484918709460498057897459,5279133648366686291943709844982,191842652128767308475610779109054196392589065823743]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 85394038348451124514644512173269395624391795107267294006444663606356400485545890565596171860086413059685716968517963433311279081108327317233784333544912565161024663965443372182163454330454055345331643275350415983122842337970454352590181639412420396833615071473532741157722690039125894422092481784579391930918695043756038572720971647689537942085156643423542868499382653918057020421019670021532041527202851065807726573546355308451536042830457887886662968057664762942521165447089078291444377222987569343319366899951997758755596771991198023226205046342744713975528109485473048230966567034113746929123235608481610269650883220090578954426282562472418359663111889606454021467500987934073549457398847331065363364503434074167412240345087504411061826019038372459062891518751772370611527386639556582216025239598058929164793655043698107875521742626531702783818527463417903197196984242453686915570089532403111599327469971049464043386868614329210205407461914267189049258472349818802071601972002036100502122626238540194751897151546019185056927680807615190179944719181738083400204585344673532379927452356353981838418450236322166227832577115287330348246353613073900213480525052509944416541418108146249817803322166172745900553503993516295537315208416115721844056311207177060953913918357150542141569260630272489374973077744843535666693462993310518153569829405244544567304495394197555966298387523065854413494855497195765029323403265519037242319101427803967034364608294256724017859606583684556110190529698670859793687470810268154506027477340705778581331048581916849450118812651645506077640851059178513672460269749271594756812945221882930848815621687494505819351266780797993357355929598773282497840703357810844314762009952009351386798268918010544326241716348097383583022842769152966609282651315250420860313087719577881117868104736395227375977297394767236669174243486238786644329775997197697550763163378038203299441834274999803054934371354110961874134006811277980602671142985653095125375172553147646559692916892997037317020763884235576182465163931510958522212551210986436167461100351380748991655643562706661968533964983027213291084370949215406845608855597462685184485404756060734813114135232053529299398029518103978772637927945084488370016939364987049972091803964123079874536997056934780416576466609778883157562389382976419757077466276544489311759214022512196867271283394006005214777465864162427640082598308136432258637759740114844397502028700795905765088829243294163461789116982732205587476509620694843005057467817436586498903430441391758562182186499312431890318637700361651995493637135405118255144179441086029066097252412427962929771567293663742905486360279685896406144642053671873634870775915428387054606991179136442792112025515292783335603130805666147692108751894660030613774994228938677116016309651298822099072093094886377552750579299126155765835364396342443795408137588978481831455752701937160697686021599596805239572154956932612116668317159934518661487945)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [7258716076169727321545649778172901950622073161659141170689,883743013771136959699151272264453783483364284415868284104408671746,92604047250977208078598484948096811146280727258535644060821010,7871783135089207699740047655433101289544234066405268497942,4842287426360615026482587650458975355085024518502471855243641584362207328084636163741783043920956380926430495556235273814,13070501925280988269863975481759904951682954543194974561960,5449923915134233737512195524990997051524078919805180138219148488037736234786919006645324238088494370688968368,64284780483442625395964152784056235250158006090193306229417653,99389828180382568542418608468330082004716763588318,13070501925280988269890563935987378853090425562852715767530,15386820631308500771537695257830278166975897504157827581252322540635185736716711925827450825713390,23853123972658047252902515537192687,5120677323338031513768032315132,567673484587643897938950538386845910048393186429252434306447554312335201666536419969773238389893198331830141796329238,78915710080615417239063206609076253749551214264714239245652063250069189090914336352900404151694363565376560801585,135618056532604915793123354305377971998792777586336299651758486738153384600193870155126091340935440179,135618089923703613646796059503105494536001735130393706158534976247917437099798457447524040069099923252,36997412993723310739679069849528118,1229689590450466052846632312880171852415462068806439942813455859578454127828493804108046088110093170222903,1032592053138819282318002425123592625937540178729670017452754177289409595821635331237830287567892154263357,23908908860643646385541535818902004913338099524,1878274002845172221564238887931384113446613894233546640565666000504694530413327812889080342490,343619555180926900069804938295100516315,213355211594005144525231846387626747868,15219946644126633295724647025977724179818116845309841668880188271860971933947096682933434282256349,126048834611672275673532374793698416916268649482637121865224483064078992940869503694392700084594780129,40242826342711010006213884897699810,4565831178013690097371721869286,38944752108731538506212998047082471,4660715593781087295934627337664347536928016151858161199207246568158861501111521212530972731379699791739872604327447209961,168454879406279508639664053456330420070396953995253,417060608902710102417711102808823585480896521447736405847812913458960986023933,329669233399483758415451884721966327806,18057395168632675390326786663836062660982525392311037835422461591950875401379513871450350966810623]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 30301473823118154368556773761537417081034908733050795987039687497888740140601332338898841740331528616170759884937718218983523234300131506497961243502917063337658978140777404613076750390732997827877772411528394999795250235767186928029209088682432917394854381783755712629275256035542826474920818316287584387933310279083718914776208081241398548936324158543998987887995591709526526432170713197270099218149265928185928353024191411948977329507426301296905848323427097160941814127446233914068377598052708054251459804133032679995895127704182265037579162826460682600284211419692217546811245683762382519357371503958549549793577436093329345450798631926512289102808867311950328656666292266369772257741806664892720157041012822494510121500410104074302834405625495928802880031911905407437030924836513358292323515853828289824791720113581881803439777656530055355344898603678478514914927952282121500917859730472553423450766243431326068068654611609788776388019803532332181185769896065500755028502333576751674125883577197858315948021637804557494358512269219935871112923117561268973789957993632296675730343169150129016798925920339490192350613242325903498896380743787838887577229687108123351437167929737240712809486235356589831622245352230703572674743589482295548451714707141546812295133697018839625209556098162491255680049078962958771140385372058260497791525013710290224007526920653610150339010979176328427351076727987972691325430250662221801453326302106476651050747514719041936586566295028391629522028802142926782349259803591517884642804402530629213966310609354776237095119772137299928142399478473310404579632187219989771333371766656725949739006023124016865727069019550811145081477841563785908440065561147324539420696446530190453367583494981801976020081455830554127192331989786833429303724649722294560379142689612711736903942660220158196653052239398794642699627472976939740000402165083969993110504223458719219722639809691835760199522380567090211284422792639753198580058349572513904086236959879190924925216601130161113497786092726877357388347757061406074806394626210246396795203752212215806567052785160477872872490844884270294629580945103610496195821817243573475808406064815132578634189626909738337583421331776791649532596181193264545427429883199768933729267493928892217908413834585838950513185880735637298616889137716768112789759551298241787122932972020597206923749621865654660463128598802246373038900589312834141683126692003250407563637103352866035426068332229848568189040564604246239321857714986101801666561776069069277170614108643440992162290614498820109874326634365104497239548170562367616482286072925287345914025447574482834379348583506637175489813724316428056964557141693835629833663526260059011262440760189282005060132840937475311519861850613091352989686683963402288546971226895166867010808634896766935274517841030107557153089979756065865074566413035683650191409656090806224360996930)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [20563034874946709838655573267213002926859593868,1878274002845172221564238887931382908169473021716480593369694619206978207782335182066472298730,25962752021863252519119547878779116,297766625527204496146905902017716168941,1878274002845172221564238887931382908169473021716480593369694619206978206306271377204791323026,2069001871613459173593639282693170227161491,6214552412815869223650553121522885275827154745838876213239908348832183,758612355080062161090155410342149081521865848442366778590036601274,15386820631307650839054244969933888783724322993901409020884541645479576258614473618957593481423296,1878274002845172221564238928379533043029968343061335216224729562002602050479973993804969650633,360837155240640959505168326378373957018233960815743801076571105554996800607937560621407762173386137007474470049450646316966324697,1032592053138876320321018261916703061435090272456643330162557305354207056970301090019308400882275632392703]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 41919608185159742587061866883531044465205065242979685690937896897155999018160629401179123990533872579756272541827164294199318717207598713099343168256184920365280419947974484919292937987517127358639483515810801042025916260754408546951348568487889095028742782337969238069114267646702432619077011404392270013398391894501816979468783577799664440628120441489711559700580650081988036435481697027895221177921671667047980338118955547822739360450913765379794438859385376118711374794838732390246332213208304225659411177204096855130933228289358703150206194467702396588844317111930626144977026594919885826976967087210756408701958298002954870844454395193965027256895773619397390780633439723912594225635344808320542953872116770193370882594752428912317698804981565949682688938076707844566809526223701539749256778419881870935129437915744009898644341281565195367977607579349450665362255278859988635825386263519442621538747613614146416899703328661101026791897246937658474507479528006661575575393028329563225218063788120118876187427289272204526284468653603276640291229896888971936564637588018147722859238182328715701549974890055336050234013521498527100826697158349349224594323299883911790620304870825833213927745567321998998719000594220433207953795326705861478871943897509517240735833923000863457770412774064963355787508593651865854902517338719099661978193529167585255791887255199332050055436980349504631635741877283007472445282183741808940954321041165643929803899550118562044309882405638307314458126631890949996146478798988592440010389594735611877357698581804490292801922936324534856684404229344339724510831664719639453537860654433928884217205495077086091788478858521493233445066698519440879073463036999275174995412044404872636036243689876216132254847475543889666234298092745501051942485476067023129330360946454711210586545408527372739785702725887770857814003631711102132660380820269950789243610679118699253871428844762992529959751849211328641030208672283643972353972157543025658830447650178896368166411824432047350999930522930427205760789378888986849459323481404690023339272292482364558753041455700247944712262685897540063604459624547833257774970135772389207036191967990109692735856698350889713703698387527411639352666455327039491093430102141361764999208062693148868490288310632808024445469388630413114379702962162739730227212009276080508871154106335998208205285902254238771809365780210144336682995701933456580592579978573300141997052001854692156540705634347315543956073015077086581837517870509305397264099697072223001000840007623868509884507953025066763990557412763557734782980409580479528889032645598642471166682631931885743139974582598136629643689399319431215325167334274383272136454869913660830973322809375900557929632185242322817510181560643265493289740673380944909829691577306022818186086053017608891810775409112669818342464136953641453618349)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [21905774902142890748511584419687161,180786690877116401986188154424785021690,32454083870705731396463146419366652,42090562382721712225756150851419449160300511897831783672961740816444151626117936796004742595747133772010442828541,40242836263157024138059985339198206,25962722369331634455210688206875391,245256683492843125474923215834355018496,10142324025361441522929803233078019,1530005232583052626827539876662878144670470,895967623865973225473573257431908028134314003079013499183043172516470259194435050159190004196678922513161,960866084763298995719095220484887620528316991672527629,10073617124970217904919612028553424657920958005940743897969304129484241915553887896803442670287876010832669454,99755203720420942364847687394837394323079843392273,7258713083014374285653138943535753966995104514362279471890,284706037646750979804315091411946665553356689416163523608497466137,4009416005026060069701144160374779669434740227318976634601863284335205120776514330,170161873905298689222429283449724480283,4922357907851473458932661791517,573444380992426457156742638886046262240912121622879740046474697014040300970381825654443144421265031408414,20690444829461180379040253386304287,8511596051213531707768802212633223912558644275467523906057527381711494659491081376718523432282914,69726994888208894274077611262277870778711437386411420288234083947043461444115254569922579085240937251,69726994888208894274166545014566312615993400382788014883711075917297204599198997344014906739732359972,69726994888208894274166539586812129616796739902898092601465395295266673397297557994440656368804408101,69726994888208894274166545014676807957408717279986457645045225873613106435614779880328709886338771750,1039013189845401818891260225239023656788568934986150358868318907013331424109148333835655686951,1039013190391792271645585653530296012200063383482485499729236486016549143966410075135996439336,69726994888208894274166538681633982694903911686388662866301181804846061756163097402867420266762447657,1075202158048254703960793183192840455729189920623961393286548135163244293421659332923499210768703555742506,8511596051213531707768802102137870978709845828582467487123293164356123364557485627856333385607979,8403950132529746254323440351421249593305217659665963877485719681096048903019469893427057907034349062892661548,1025872818912322540810966839773101756995227979986469422678646330386860040679373667365960298883195278043949,69726994884134822321497572842692056288333206060878301326695515408536914254679648205215038411875920686,69726994888208894274166544109940615449460623636139694503336795813625449398882090785752531677911034671,8403950132529846386863893049419306205021477111058848523466078723858385173139398357394229073613478213974076208,8511596058176178471375904589890007969376740644491939653798094697553847417286507246810058589317937,8511596055689562289326970826973388985397533449204805412737327205508198704691636499686486010080050,666184813034506946833207196898968855994664414867182441724179426847592401559477029841207523896847146395670438477933363,114991852791363937016701158514015611705,129613766680392173766259738898721942332,273045939292012665349339674553376306895728121622625033867515124010734526416475314724449086,1611692281590009244450013146703256426687295,1486468370563103889895195782924636499585857,19106298760414691447588567622277712189944490826501510322118716706980473672,2047279631194966052665926222171700420946761,53119277691167084980735340576671903378805081475632559774467841576331029324,54886124755945469310318638077414821894632565372508178732589447777623649102,8511596055689562289326970826973388985397533449206997665193323559885504231940710924215969908894544,137758661865838859172187856236729731843870173539157,10293792992105264770037235016784130790145670010506921074361672351593736185001956008020762456296263603418409819,131243588474137588948081528987302045251419076737025419330962748697675888475483930950325720054600149853,1075147476780135128662683922519256824683715884753756287191390500003729610828963960584337156482883297323870,126832664776050026057475970586529055029934414301053156676514232997857814032784936354818912,147224191945082769830918365284516884311114144129098681458723836649500554123585553237650274,16815703892950562350283254057313397214787251044,1481023850745009956058883831352976476482405,59463377576053754148293771362131979473886715597530417087130470,93546855033419252019039353671930781261170902444906,136925088326930760595301629074065337196,136924114771264948431251200371893480302,10705479385620626995433536787543624029733170034,4697656369090191213577004732228618142568034540796501266857378640921540709942314554601916725275375006262602624,2285681695678317316783732485023333843889337507520252024752763801225313737017333188988771937154,4679299414620782021487273788146153796878550803655726927526010740078610214482157809760078531465624786112195465,29938936276056856999527197572901772,156518799445305631998595694773969669674056073252258410382847448604527183375247,6277775275733254147152038069333542681390292744972507327377,43243523477422841977710371722767250,156518799445305631998595694773238740345979206076770435956155700051415442500503,8511596055689562289316114656039741300182450075623678142781639709139333573455828055583418669443993,24989711411647997950219589423770525,135618089923703613646759004223310456105436052352582912814751692627775457604293216554838450141627788190,1034831797881041902315717852939701361479257752851747891590929231776133389189681420514805928098272773254047,30505982130228099601593102870293411,29856945022911246256150563133107108,59463377576053754148293777346254663534831599426475190271912873,7258713083014374285680392011979001400620936962589162253227,605605140471779877267176974741839797679659784513537360354857233324,30506011845625926320794537049238446,30506011840787713978833449515789231,573444380992426457156742638886047477015669023429982928050173995488069009049653788698828284228287445707698,18191468802523058662269855995884091499508442388920028181063785718466743387394574339094499443518388,19472896056278242406129368826424247,573444380992369419153726713137473736371257972806357934221158900622445623236883594181274139084118244305851,120974352615259122691546873347147606973,159522126326467698709087526930568752063,24097879605147198275681685072292802,314022468251259461448515064569265162660817937136864537263877363156937985873327362512524662460166189113747741589220310,28272990821331103357675707609101033297436612033545248582786591800948370417,52380618858667441257778277566409338573821806248027890264523018047567311506908987213496314460926372342853336852152140158110795655929761038379762227194879]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2044214006474165759815677777516644955543644209745392636463286739176147401608259620689138712244561419035314529313261259475815214894435779342898685767225593318919598228588579055756000964105291208770431469580459817533911578240754136053617797904296556903601132583964970179358731205822029228881682037923547200425697409200993773313983879187370704501759472420027565995215480434314822847381284652706721901803935902636937448980940998459005028785415070306854910878260219543456669222776490202255339292543871908583153662118107136258384718342446607098819619698602323196159086329010733865800607502034742181413270131540653120320253008501943681307160602192773028742880096207906588869686177919325148472289543639677477557840907794467752193029795511115018535819942778420670553570413981856015824403584585037537798136812979502133698724454845650519795264056438206419081188659536333433055194903821767171773666685730320332064966288087984571529603195540831650476540791039986412964936377358609219448830798265160773571584652083282408253010338494477249486769368293631270343298635762420139943578817116341556347872496360882186065193531528024869612330657489143843372396555267634813805927148073243554360476995482834659660955755467365616572461402960398995885369490676362190674486658364454707821879584576298556414616934907279143621247394031598576079498028957863482894725521663181816975350775393569788767001697175821693649700772566949323486985494766183998067588466227337891841972482030004950627374244840310538980436041447820088215113276287490017818262734031116350668195440877237800541580353308013142506885376271152066011241212852988197073381891416943846165538791362756535606914334392036228589545931961906384369700422255066039606918246964944852461998585929975988632430724089890646062476969944525981851862643608343462928584310295208972891758244389141987546869634913583157031262633892924269161427041655099272012113532933301487971173457939644486002813731422765170380028367279711300309839868564838774862703953615317393019536137917839325620234587035811884092396903892549177756423222887880284675444007702923498587290148515995690360466133267559280797240242590759273372900712221932761998258175165157565519208661589479402257616350389036481316505989721253791258653978130649692915144697370214504847676646268901169032608640096878924841121415992033227026189419511945407773619629400260015394635260196522000891822362339334227923496962027473221271547821378047762178874386587250417648551269961623172550211737744055429655366632009012630422783448742199583626535339068499273976379583279415883397093178697990679356184953568483950586119737817536712395330566179844105158262360128630780773855661552847831140352880309589806784257810453054289429500954341092701614708093725021358823788081378429824844692123169627969463934540157699974125835415414968253668022374701165929782732374078420103686983681282649564372472463276836861412379839086340060306471084167060951193008960386421476399103139613173954326722166047217666752600249263847388319678865619979717016213390442147880573487094773885500270386003977839888577655541053142103417542682995190237917187807780713115808130641474790804894784860236839596886737235684349333273574311590397646541596453)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [16020945858659373650888858298020996379778624927755879799537734707523981403366493909710749103664317,93181390263184802066132735566835991214315172048084,19879361790617225818272896542850422942159587590279017457991322535710993646,217129273618728277896350192294897473938474657683203080457163061677729538747659,249909630465693352466323139286000250124,16771548883595121492341305623999032020314139918,2357312293725581489278889864465,30506011845625926320794536512367890,129132440851,140912934930180958468654495019331005718,766340950351282204969978311206607451845228256108784925,4463144892267073285137925789926160090047296138579181579579,201392078452777630903065320153860844862,5051644133874994990240136027133720056542716850098651016545,21073691111123249069059338244937928011810496271450313570390339816709094690046637246907548207423109377832293218695644855774573,3235478306095723505380086616666490964641404139834668554288695106186638,394962476654179678952549578123123268038652774992773023331560566164,4679299416261286867632341858767366425389521234674038207249719082978288055444521956078180602349348977194937753,29856945022911246148009197032615323,68544546035087536803253647144818879199720194934195703175899608720376732188700555734839211501669824885227499138461,8808056079004842472415648280903705822892069340232867039432487780694102773685030563294690232150887633237683617,44495469987482117451114978982531730276334646472037167070674337420458397989500211453737064448365619645533491670449,4842287456421978442939114506306701906900339972673124496192714849048307746786917479965923653025922835230134877125039205812,571203541823825924885502749123883591246030594657998553068435743193270177536371491309472244033471088012752,38332820835930419957091026602997914230109549869517089898602244327501186092933142010597654450460385181197398027755,5138008103359584011933123883229913227575746081278293905390837502497980904889054340977081763563701495780191724,5138008103359584011933123883229913227575746081278293905390837502408777924094769589134109677109716471745981933,877113390002290948326907131509970642595721003117718790441850220017,2015865205591943638106827291766257961483545649517189783546444962555668339464711672,204720584246881338859006714030102195705,19899295325594065377141370356575216750196935810085322461514118654158897477250130950661617030016778691117692962774281901240082999963397628,752628608274163879724995737911732956459459885488824360801603055960266731554170936626260128321034309086719]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 16273864628058379725837863047164758703870062853878598043239743968547069066113807733779478568471675424768053647708324257632970008617350719884405996697373529715186520761786587368735090013554571439605084559776306380060138068031600148082100917194997289511944975183799511140951243420721824701871330974704742440890446964826549821532013184581684630043733726701356283262573823626714344972338734462667456531491510380507093440263337504702768464838018743999380748672606404357215727768931401636710476723310959600475447646881774099977796590326285072476295270466213373928245000772674860682544170230058857059038523351313384778638741757854575378647524373179348468159273930991168120255615364128897154993693990328295788538787755803229456335729643272148958365352946924093915295448199803221220473252093310547851295222467981236655113435418647242128816660786885159623823688788671163332496578156343697315726234488450645057478983604293693433965450955872876131200867347730439737964968445961142187610245294941626021461375952977676906910548394590498562687150228284502012792062421172802778093771638326307862500566323744350679250161204089015646527051513706579515735096818059049521031229841946179789335570633910533775676093094584548078877686822840084450544154836388435571453105203572750665956013253958569635758483793823754893071746720465749005428053099167203433866085101514810798809669994265943952390613999978294511661633455552411470003285539216534388696480594981611661628645290810466426732377461004133411793278344800539297541298648972492632138437131929554632600815627603640995615416682401987691105036821900685129093729473203052183096723141212224875803927784803480539638975035352270863860250935618561811744191815185143626999512440655053186472488739648193165640107241809749413069462462802910262917892625655690303743958995991164288446933891313815222422329195999961086529093682145609264712476272950883188257931586946615315667561458306285653892565493651003360115165013760800090866198314407603388016755293592873295848163937718404603026868380351388681869665046208875899129444655313683684910347390833767713396252714387462713632353967036857321298071760526702076499752965442476968433447287824997652436343246155200104174039743615787869908313057818998099696635120635004450182224095270004308186872120230809538648299057189141580393693532059812800069171811379297192382135957771334930034671056843276113665682899285081533456036800586362736986768627788452327929219572413312355510071795139513700959342924993213875619511486529019160638120240042309142369557771345009323550588246168988395712214271907287758654119946786240279394333437928264131570734287759474589327849985356903171795895793375404027070829754520008252608413785701590787702273430078843635156127705427265355786654020164470394116333692216491647045675094112161519573675946134321219104428406626880449580396237532681440715744813485843159157584735980)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [13448024904418006689983069869485343849337125770115859171025938205376625233884016682605122715826329529335749070059972424126899839507213856,591099543020261040397841126258142322619664073667560521179684066075186496723408245917601480218544512148880028720016945,42090562382721712225756150851419449160300511897831783672961737826577355500496505221035873987808203011034561228344,1782784784843392458291260730938,42270324398794924303762783808040507,2941563158437869562961677037117,14767376976243259226904709573684799,1154357432746055126354507176795687071821377,30506011845625926320794537317674562,573444380992389790509168662606085549742708256460562246423610748974621429737510912447243724500241305677396,573444380992389790509168662606085549715748309793411606628943733887601799063873768024408004113958342602327,153116095721967708495363396102427774374458678539696688714044542958426972658439495357641409886951681625,70000534789110081849263754569445970352288727120383653472149001683951589865322169349008825205569728093,38944762012252443229196140943814266,17201266128686773403024485774700271,3016220640196466693281465321116433205004796397453356150512,1039013189845401819795996350356978109899743447713250886474573982987099472046094788465149456114,50420746497902932875489574917167217938139586155109212395745011,70000534789110081849263752759531927444016145791534401458999375710312157145256599337963441206392368887,70000534789110081849263741900599917810131230949703144597479826805325249462936590271133593077626810105,573444380992422385571527702171916114983172580809470788732350207281911135411181074598939912589466096742140,279013878866982094333951719363199932094444461138902543834448197208488020507526209161572095,126832664776050026057475964003506415907662415196297498938741683225497160927873372625415937,76562286963456630884604511905162233525153191108678190490466909656404456323756556981232822336088026882,1414231470010670840740962135644964963726829981034751708910727592617125435884681427696812039422628923437914915063438167761242437037929,9927283403334457489553387803694690056612087054845371203644849835650119437700318549791998388868538697760485265,135891462873202792283669917085093146967379051395382855111929619367128555255607330867780964536278953947,571203541823825924886291958361350956289215397364872932905432543353107813891916457720104767570311353839582,573444380992389790509168610725799056422186803678453669035313011063129691188856315729004637890577304760288,1075147476780135128662683915109467960062008981053576412765265872082878557755473860629250093792831788396513,131243588474137588948081532606136131222169464360735466467356709843895899325987947008309262016432943074,5138008103360017892459877470391266282559627245598360622886158599363986938890562374618812192277090531144740835,42588100623423078063630786905709934770744441733601050430124006,249912226752828724531545746212593119207,233349987393390231663423468,766329989535098797594815535810925010195856121616674799,3733735970368301969457898139633,70000534789107595111627839165240014321802475358570113998296033920698867396833275116172385833730551794,3451292822257730143566608586038079703422606903560050883860191232438262,30587993255696332305465015570051067,1125504612617491285173227113517832218517953956981551103]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1571829542353616398895280011769706258179172548968459956843749803645782495779260570781252972870474375643593396906971206501696353455324324806036771134290122281956546382849895404249911872265226835548718020342780310318922087285837666538312628966472927623230839990961019810364413771398399791879572739637610366621269605806735442699852158974329678876124872956231031931808965913166014718257042529365201669176776042060457023509877895231871316716430462495614013313624007342194309868302257455136533984314463204690755192826648579641415363730335460376075740517182898627618532857897986061884562199554069326576137867235520478174518475937204066202023793648482347666552732943254227241143398366259967632230805833710770057657861292239482053213524527559576790116042601968572404634559131813775354854872257738654402005902599928933950991793493572105201125645966353769831987063091427990250924283258184394051505081286264280067917181504575301925231052587249855116442865901835869145590008250706152794258764925970018691306376293008369463706475970637332917409713502984125820675239992873033707272615677864271868828800515799134311905353817097749557259799257122903131532942758252663595872923285541347506926332823496009445087744087478500032814714981853559049151506566308566430084630157035728168994444213460406562732333114929248415175760034692915006407634763954386048212246138157926038898222671382944838901250742491775656784364738158060657361801310427873618746893788308462958193940676852388368762944633536730776051159358162798746731593150116438661544122904536920644218753562314101596894771802979894657788330104620414810767692972142531715519532512304590921825733289165463092242620436706510122825913632711980866290241149367275966494525910571355750450304370619842070793602682119323726768171332632771734395936903273176402043683137079570098824433352027179305802849898827431383032148354064808535711758387147649953380361797124882224123829893911610770058956760488562908493812556975389309818225797985084382629804594343883008996980416009292444255326984808739775852206860694256853495030561618320518020271501374164210494234379515018360835617388279791646359104026204050762161397155804443853177530365556675756299145856858719645752904887500905030913677456436319154927132312762703452767831247463378814146382150879094189442900305551283901307460931088797571084819913425603092392191153890227946633880998625316834550985419766163255659818895695406867286821513984911384480071577177099760607434386699175033753748922321950124952511307950104170957184484953812328139394906404911833062379166967629607202949886386987206845261552999544371506699167151070886083450627563224458509413214008918864731173551559368895562503975043054160041171267712808879300421566597739678590154165271662280534604992505371557383247090413369606242128997704783252108631102759090787216541120372831232295801836750404537756729320140806342048485952034710753482849873414414969019531385332481478623728)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [766329989535098797594815535810925010195867116732952665,17201286002218911280770969779351642,520872248905605831055888397276599190698786804893954184,142244597072609840713368272935763849360,16020945858659373650888858297940070464645035577511598659151968033556228587342754382309379488723189,4697656369089490281703847485537035405045046210835461884776930650929568666920707485637666303297897749987569911,573444380992426457156742638886047477002189050096407608152840487944559193712835216487262850082556287758606,980124882026183578412880335027730003833237,140912772552032865212322556941645164951,2582563900555196542855478786078780479187995002962415283184739508875811017144300150925007963548357445743371413496365429157,72151925799181246251046550765279204416561086002953801388111491877323074129477559335233470931666360018188126761406,72151925799181246684927074532437658233505937632070602194513777598635010374674102877726076206817916633774817391051,63217439561929631523219780945180457244405763977676,72155632095185525375181327618263745082531851759101996216852912300036647395064627419744306536657049680560877842897,62992386510038366514815865411667554676892084322290428164751900758486949832314512477841208617429527161086143032005941799114444362272747350346258303654332263338979839]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 204380330405714690889153665657419777409131349423631378760231208900919534569132839163691956940848113540374486465837707700089108154933335574698020756618897749247346550748536244865720357598362683148216848888469321069120102043540999879895713834513801795019890207919199755154920132664640064325621042773785669818231183230412212043673187543373556724983559792808940028489721761951392936552099249540254250170258577187688757630760863680541706725609563102842477071438268479546530929444399223456959482016661882326212319697265441519280903651993980961331424439181720244319345442690905935464325400215451699912269888411802611396126179570187979847829443313252116100436832750009849755837745339295903036664848746129398456797011323502217954370268776696895275781155987567508865442949003071740041938307400418397452033225898402638854718749526178547448853338924210561063267445483468302593634744027685926431908364918278086290454218237845228250965864510814704317417617891888401307194967057360484681877928409509532183454607964518911243381345810543352127139663214247002279596211947734620722621937571374286095589473615364302426299097241038802966865353109371614728583689172415394036029903424212842712039414353202264522704010017475948004305361384130468711407539050180091804842220289491404042446692074126938530454651166709596223795793989739077116221982624656709450694229466763937586069679235659426185540849970171210598671559160383331601774299281473950371357294690952144956834639554199710964884172462090580033246170866660297514368528629535598745490759641480852202764318575559402256664881823529728543972108435263882505848728882173597591195933764114352921061415460020825186580981621040993872317236010226374006859268841595372245176207424745423449660698750404902406216922964730006620822336295391132753727700705015388001327061439108643008488217257671731505859622153892799519134703176912802878753985266033447138488886485731438199978632467435555150889182721188170445205430065473576755640634435776150557970894300984471121665037903462329001247480353397416334273275224998966899480471686425637406438357339553386553478581384616893991086340994000192393313204275262456665253502138548562897682740311447455350126844663914331205189484694599472352325787355595393565567888795416676271637196472127079421590414152425433331369892146379645358845979429493954434051682108499285989546104753021618502056617975982758608053212199338570845463919704173146427938195620763777686078160686107585536096660496917413167190062885415805555366142962704125074396267076008476970869991832568265434048881719367369041940006897439974130658138600786625941876911372574713321649181415159829612372988396549629158569234371742884845519407929057897824349526859756678111447693794478906720382831074120484763609973744456949911041729085772850575317782348288807227769213568739818948044203093229376667083702624813822675526875540050910423890044143759450581040464409143730452348908)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3683346386801038303242825474495940312688290457798410819930961507251299326970049090,324943386143256339526924484286482845093716723011801153526109348515273750825045816547803007189552961530314307384207350790541652645,83124298388948313701013334826035406037914486852091250322877707464854456939888302139557457828780031572395270714291,1154357432746461229925643386358221603648436,184593778546138161946690703777752387059780412611415884001523243151305551706490537304755925295470711490235328682988950367761268945874113901494,45039895485183296709899062777656166979381213214704142436141037744930197800354153738975500432046629912319378807091289651262398,8808056078731302555218172895078734532352697531080115931234481440093238013768864624935090014300242373941244866,69726994851541250596471186323407018271620241555437422161707426844897984181667688937552727005993219011,1039013190756094566509311578239838086514121112240725923875916312440039008090919212975186686917,3793058794840349670641261695396541905690371660660119023462740339464524804665313882123492279564400352807483418892275135436,135618089923703613646796059503105494568912830931863543394349082560517892369404727426132539443209417677,573444380992389790509168573655142612234840145377552148167955386694764834835049989998982594542671954555855,70000534789110081849263741902477192816458264299861450756851478342813279768826170826336798080933934033,573444380992389790509168573653333360840507079824058851527194638134557491324649356185570921887368959079378,3060325610301572770359120311252,573444380992389790509168655189961323551605846329711912371469626718803802794892328002602595182414244459478,2986040444006019122458901772901580262799224208580022047891162498264182357917417012896306206290879553582128897700120343516,131516994814735465742184936608315710167763869067482434751471810265015092360325416327378561114277262303,571203542257706451638664914591535175321669861410905713959599137279696452356404541970633310408993262384096,651402747754950807923940668554070622441970276566365304811865730073748802196293929177669419215929803164866856748168164,297767761342142300788023593454441378790,1158601315263515148342795819351277022105445317013528025095482455814756048542646636472612494024074621967041748681287561262607300410494053402129406,67342110589660435800328900968681733638255256027240526557284138119616005768951317188621232171514510093326970106879]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 21975488032809882561929906187945653028974356755034333528646696164527822058546198367920676900326096440380269554005477954806468269896935936678450921688172630122824983000808038968293177301363479377831580597533453190938170996292107975689785367100821710732695398448747441121124573406927187285677486286283206060281241871170316308981623594205156789968027495918710934912617472073158037617208797671410254454405389215671769560655520811331628901693492359377428677979586694752029499445119177769269449165289580330715259974703903171068099830162894285517696897694426131905848014075259592291127934667051073509040144254150474696119477423094292524750575968500540346108747719047263201228783973580481054618586951834142068872662365451629718623139675344084546154205936414075275373292968561928647475606899552345702114137664546185553552683437003916237613427418827313269868145389853116989571894138917292336987799540961232523054936602153993411776575744276110787888870199342621264654339699611798055038155034443053047267609210834581333187718220661175081875705770036485081357675636977560710964522052402744513792756191461401526781537399652277894814661540278091104055708973419678989094531474469512282333696594702762499229004922817932770718362398453583545370428158094177927342821025728582333968064787564919851169851984600957917450769514957760836637563647635403760466660594223137320457795647049415971858885856208934879508780384554881683758635579381101816337421159069930780398015137418258961070369940102952282152923702227785278287530016626729469449629151281365520606437131608709623064532379857945196601622405472283480063667313302448164635546511732676404154736701741859995723905448518568765305568561144347243314219369830826356728143877516738407101119723940033753125808673853836182672863863779332741687081706940535376147890533821877098790766558773148561459639886929482486624554611478481202102995015783088410784037467115819743188373345583515406920692944144231547569119942335145535049619822924085613496335327952306629734044761053191343962977285306465523100354033304706950462026158543236411208497046031305795358563529307505783608523095012266570197719875327748371045804830784287623206718157522042190734584569729559474749516870465905085350789778162214620820927785800432353159894056457368734656708515348175952707165688168390580090610003222102514249360224791205412300038678038557258460805290010612365031272944765933843385419710096053369091410794744074737350300879784384489643869051806116318915369537332902197405470770764186341925509290765713879293346389176564252360600364310528284534218483161114621427534257499850077462215261321127410880020995896534783496352856508966116132450257759044663968383011860899318604567968836815405712102331201697270060553530993549102866019763623670832612135987387871861185098869479889599662097520360266448471556780412911507660)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [13247764333598466981726921531977709508840502297,2783106833409340887774589137947,573444380992389790509168573665093274047788908623724081779951910911090745706766366517573123846859416253476,303281821485570323264683577097206812273174016835615604485366792249615979398199177530811099296309029675284945684319836666287207512,314022468031065669245463917056662102644829861946867407439307345098868238174001311159982715600965381534875006053495932,38332820804573445952815419562580823076761457716742751410140041674392169889352768060658274825431051536953984005314,573444380992389790509168662606085549621380266926949734909453627008288941965632303343525776560950761075907,21156363473346817226799973795510346310059863966060176837922133286212506406015654931729568691010559033703573617099525136168239,573444380992426459643480371144087988969900774332286300501794967457385417139120858086706781218471713813829,8220470243250240123538068380721040946771178136576484420408423832906117364817710504763129428688735118376940915,95279790655079498545674653563239674774670685963084457865401452382105021204399735224253558967100298385204716181250935707880028118645915891066,551666419570338481689184027742307058094592572300192560034008164953913631031152619389995160439199803912657057397978526,30505982130228099601588701602035106,627198254804636720206680161527089017038054941562291736497904834702284512162850787061992943759161611629992,54640135955365504594885038433585442032903308394628964872730026,119644637841643717997961270835425097150,4519251309120212841997795555264984890770096754630575395924588991322821752509924666216354138666512637813766343985698289102,339010099156614831800349804080520359635007505062006652900804244944,26107340642368196984394397104802260297750265732105117689887926559963411984759812011486,340162675419709214986518228636939320081522535057914508952646365263978549523941,76931048417882550429419196114201459868178904556112073120433285891286724629111525105634119732856897780925228042909852498609343118144458952439513883981311]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 16831031774398303912663944414765233839372056764668801477763722177320744438373790723260848070154176793546958319951550217047577565706844918667041552507015107023807003962789799375286560456672026619298092359361879208419597523877710254574267681098006450755159758659306150274885594120611689171850978132925410090041322757057993482195037973036329238547536657220787914623841717646189430780099271093883253107399195722807590952505861333274934287085847159274613579254013957227610641918127598406490250272887215987473422414046416116444978789068007019127619659535110930380008594995078592690891078840719317768832962655668141429871294152628442502059546401323471412776589241312021511363373090425753119256926611661768820339535853376780048499032166378221336857700104220804800013461265818999088649698194085786638789199104750238664905204164752401840815944071758159004539190712968240148046307833269942802914786906400587971366124168826547845985254013611653465252877423325914001098638271751027824954059276455045795303361563602995688865595787791879008150319157182578879440298158826761005605589895527477976168982862013737845819703741894719130469452765129534121428951732699310984530398143820022371547633292964060014669455304033622315689722149890918138389877190570655720975660859324214207495476828849109846154147300173818190920430971076205384326483444362069672883870810212167727142281977545768457009530352132053613339846885848393815579249821912171766360974804131900446267590876937633067200621374219099174577639354211979954835710295317740188665091231836196660747617000785965225648801325150979462828827940382127971383367862449438954791630987279870439543537121572613547194536164685376838835150094700454013634327260327740996203447433190596905279111654269062260932022557048418706549215196513657327085507589153458393048141691746024699985451057123880109797544409569014790008333795270856662228746388467867345597986750120927475560841329486324336089146397935247103467226971234794787983939290844971083947564719083784583588669415720180907320360276533483067101362838128329264222268031535142528158777261749856510420682027262784755853742743859105985479404820894740025755904933603881308646958293217912354426148071033957591520875388458041068625709755723042338771406402403802120607335742173510181202926911862676180249158090757423835055586301764101632491621713474004376666147657489135142547677519683602679482620861217385487231964391441611786689832005324747592527452672246214769289709555713198537452549181214837549877220925611349779731606620864495437233064568993052866992499584213064378595648153753657940963201879542192347895921681763772017922470971074426783958846111687029886250410318118750764427738995329537095169189500797996165712869500563602473144919780050389124012227278461693886375367044979330884630729572477579602352874548132525186226383686995120817637556081558376760374986442016)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [126832664776050026057475964004109091234045498112290935924026922416283800750019784751560277,487110933148297466360927345845379636944031776741899306779086992986,30505982130228099601588704823260769,2015925818716819058211420057232520040200791424310540834079980656304213082597603168,665273915421659391786824680232403641494420952207639810880000856868084200969663859508881030761326055634786,173312929573650969857423353809058878637726085042613097732951406865488889651077516531661840414622971758725304884428004337846957964,421300393734398769817805187921792414155473261489617967695952132020,1003475371490507827580330612880986443697653581125059133350637674915293541957400081613555431028046033958881,173312929573668208536188121280099177077241134737127621671510433165733898291578491799906276173111215817222251959964910150412777443,8238818232178160695636425989299406749918854629509642523468864583230530285939836766078864252437808198637959166,2341290910133432442917110537541484270794751]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 171213071034467742935752299647398977267634339749430805418354538689115555571748774714875194180553893604037127637592727003630396523359219812584358564840013244878274864309297590012941081704162861069720794030975608624761364418757580109241102446772533993629965973012550450141906834204196640017248818302975643805270602596856692685935379536294669791471661784271910937593132294351223858884837366529927394932652083963480952161865563569485772449427566524952747476754575516610568084701190790034954085345528652745715742629917585392238885777041137612700102102204040809151339176642712669788495077210460253317828389521961834638288314768447920827456940186457593279779122913526335396476858498236988412439880701503523525305041617615168049454939533636434385858830724976104978726690503452361999763448371760513281886708036223432260122035319847431476365412990238258334841233238390583645628037136298316790628278110802602948786841932034263465441927664458942235073979353573455998408443511041111407981375665100777190982631679157596723882072909030738724452773451547779619269513753566890584675414208510617192697700851067654609873592964346729471604589593577892111748472324559093930937154004633309646957397169956044227216625576976341835527318114931897318106637293775697331922578177039373202436002345950140472505204938967049671401857680309006944579298833790743203305068742774576363370440039971997206428211651883749736634165199025068321155449023140253758336027220868182590566916744440574063967933662536888647970448609562424788089898036895542592289296341673670283870582581243327362623944572532948589652213799726308904255686192178679501024276473368295120980914893075702507290412076866031314595298463143925396898600659692952558385243693365635592005845258329162540818752293892055134676817133560590169603453246288494591107229810711829187882850162354319594738019655750848483177657020389094054252747886223515548912477241113398226393169571529809619819050984518182884614772247066251149847284366637058830791140800843022720987349552293981162105034246308701264749660700289880334367867941056732973043260027957454491831678308136147004006559561858158761723376219938659123789851669914891229958249543647682764710542429516024367183826792542354467508946340328489331180766567119900041254179149809811483489409566552390630226884736483061333859135675581206165099692019460251125327234021528436601970754157279769788744463642591301568446899469996751869834055022993153841822043710113336658520626812049196668647016310452957615311909601788145808853647272119201697241965188318640366963739663508073919807457517716839516222920769273183724852399247722096137107168426774930499794550226023947937656970605880307239464392763375847154031191411104131635565662626267401431396504190720754986574759309772808137649554529014094335309156797062115177114055346087921749710985789651347768173852027561595636239306639105942376815253139753552)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [69726994851541250596471186323407099156398363936141715442557683514783668687978082922314042366046091297,45600675622578395658277,149835219634793191155217323979370033443708432232669424231116591502182586864200670927085375093859268646,126322240952275622841274145636915004228414693055371869214013435611748747043574052157093916055003314215,30505982130228099601588705628567643,297767842768886324675622598228019951770,5709606073129982281463646862395991272282241286,2613538739826554207912102168471311239035143,37021716816154476480962582414904974742157887576674764041078979140698613291127117247430602776920465394093624764184864950958358,170161873905298689369787067662849423699,3723878398533656491556548163933,36348603679460730148707435671468382,37970849813664483375029323817433453,131243555083031928994057901524533682159387020777236928497900954527550029637703646779710550538931255667,68845159485683681315417623359571466437599010265445159003614330476966182607500982720092300286115301965416003385740,8511596051213531566952049111744020785109892767997732197474051128527585959675936087575710369167773,886073374391403111044969728024780001617800312910297502,886073374391403111043590276555918537101780446831983008,1611692281590177674412758276099764380023201,140913745711578420824692271570599328174,204716690024237433753410293867893012931,140908309877202263239162749585537907140,14274088619341188988257275404322167112843442670,69726994851541250596330383142894441777985179237666857665757926768790220172101494656923330253093452279,4679299414620781976668006399659771819193522467942851603520514375163054588973544170541073920957027881819683327]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 79822585594946939752766115042521942295484658291037110339172381724841391117484436505607403622114132518642707755010773492748724894238923300081950219316595190637885314866977694085019809770590172749777421262690043317678500048548473628190105627178620733988522406865368971894328327019476233511402916787392361195262376449803136478757520192046630953130636444059085931427388128222613562741426153140736302821080078223898453020551758209485762730190596448730555168187746724185616629638784961814826301946335066447215062156506304816176120961280997455626838094638844492740711708330905243512732169446552757810408190222838624354325105799674143056041176222667583732097752821724470808577356433078563142294220218738623128419205300794380437383321677296388571658580717053342833318408182500053963092782537873173615631791837006649650428857852550132146752992090658330350330895319029293674449342112056740916772739527021401474131750236639097513085130801231341052130498467896063256405057821838393631496814135620601870475977841669008165259135841743169273591695083413875864535743082580847399977496216556185943033030838039110029489064184376457570479975140334769038569753086621829650465259463582312550778987498469953999078088310793494496584319178319837871199935519300203089796596225046841129663999770402788389394308501013634640870111024783675412989418500573642574933495669790770397429172685337567743096215930704145293502538914766128922461384791272993196033513915816575017813240401018737550892011333365586695377136918394198114664941800123356263397226291763276847982895496961446879487725781956969484802560942980751532682209562262153342945023110679074536685795364298876404178509484369671132534718189775435010893671727885633158710408083423571618850610766104299148562171624538941103696049005809129115901428965430276745490177688409733508732241008172978974952722593802387219829842334144415218201241941324181779970850218981615821626740392217677261759592909672810740668770411460469598454150708633263603467930422285786982922752348841848089295382311158558943358748097519628988805378145486852070274869109674186167712798408698456198484442986316788856242019963593794255279358305766710650589036189828398961567423371029073792926867707467347355206782728515838993239012956231347668805056799046953431894920460185916029331367997168016960808099274672140569643265644251541259936389157112543544878301384765256968520979085393009850988592983705959965055758829310179744945959213645663382438912456541707494141391976209187182212527371064895357813399017884397771114478970082282882001672589837909867497614309996291920157551725531290067139928257150543832155845236377043681248660715884117354305730032659829502923534624070122159098001320115594993547148854612912851762017739979665011805848078259662935301968371078479792140042449692573445213435192742836604280947652581223950938560415328223262050810206869926981418303333868686219659617983988293614957621080860255494879138079724024544205263724104431960772)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [15578673360389326224006584719948290,719027789233926692839535295030395232441042406948912367428804477093784093594519829609891398082974116329994,1075147203240197562319322395996080490106396143710237263489958724512259554702402150454405410006581821684256,8511596051213531566933956045485737794872448863235040326724928149947541837827111186298926092368457,225985960004859883121437423467369740875,117294695086869232311560892440361669062061644167769,46408252841306608229047321319541738675790741584479,47371563053654512613984,3179279078495198955583523273319,69726994851541251810698529514177193488338190316579480201272203597687959849226536485003959794869058172,4119722199558726311064072417578970501854738088591670491774,26044713632156326664020482336897665,643606235189968194915139094223789264445035567191112324,960866085833865469567835760890771610971916634083670666,495763044556198456204209362439012052669787538761626639483061882995533464124044,1039013189845401802604242681333708226594363698212306587509587365783602115337843254282059627153,70000534789114558061948287493174803336114822289724830464603279849028721154726131180672630078459460242,886073374391403111043590276566798869478312111552117396,6277865072220505758905417839110473717722098254940214868637,7771609429402322347949592475318992185313638391028621554096387718026847333455545842341,30505942510100884899528681235135142,30505942510100884899528680966240967,5199499298584370930953417964232,3179181154470630322318047230665,170161873746808513385291481722432142027,314022468196217734409495579066208023407196454830384119847242166057419891047453694735324417074671894574232070577568461,36429733337224496290803960713231054,65538411529140311247778903013062144895009028577589601577073052401889799830387097036023154948879909973502931155663,1104537906381506617713100182263364248012994331827321561,29857747258833801269723975709637338,16714607144068501486533702535625438,4679299414620782058156409678221298209455858422216060744719135508242002876550381650585939329445981502126013155,30506011845625926518957326754134756,72151907442226777542802633464910422710789465359104480171532013571895818245334280817022701307326842993485979695853,895967623865973225473573383413701118334334623924245170674727652685582138754711549526876535738937601276654,571203541823825924885077753243003651493275203882730998115758870240249591928380887022682849509985499593456,16815458853089688723569809985718076696085150453,96622201537229193165588307948439567358584792442750995314326270,3773490297352181487535102900992,5278692396346439946563261840131,4842033775795345566011993133377917460033913962441088845019584579106435033289457702425408291301398731791015085369345555211,25962722379003040868005932969016076,159517501897453097896885473851262941983,348881720307081855497263357342878893484226890754129308864137509667,1154320875163365297010624036938659954211622,571203542024082869584026098395869573080185506111121934746606021130410856753072079272569040750002401557299,204715716112049727158698142856815065949,131243555083034913054930214047418894954658519277476737997933221180681835205322402653228013373519674245,388068877769407265973058476,38332820815772717277490788707920225302110834724832276534325650715174261427011617068346418889158168636669349182387,1075147203240197562318168699162933259903417673059680553463202402662627037739578722671677426859792505355189,87699287088873276147512573420050099049219423255484,1611688949432945665660197502421447647280061,14583843516199978610993684171297613017425696561069964826434870199654635952852464008310476561385827920171735233167156812129721373820042179,1780226579303054676817205793199308585868366287691754245699995689943339888254079899789493463971519548825152608635282795828178688523210,719027789233926692840324793314771307142489743766941077538949436710951450133458526856992792566777329597412,126322240952272141578619283462799796718407102536029408683577814903428950197954145948451453754123860966,8807608129782866974004705539588329454400413727487878634209986748089830578513440874891408231003257590067084264,6155076823622647172255015873248009383155401095784232991724,831345883897711122297676987661119863001768696882388287438192381075520381501562088271725497418466816876327939655838305475324447449126309348384409390866873343]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 43278660365652201183690720722837798073389355866810069089532427909323109130624553796840416090584889331206058395377195193979121799650298793393663628628229246169678336719426799798516669616011825967615908633355680515774704874334754654387484063147538639818875181263914158034485543977590750198176819124232341663818558480380124275406780692309713970012453023869360822371751166905581177040420060325546364015936089832155797348840904792648316001264831638825319791078879168435786247134200740511739174192808316326458401307127824480700692567934620700109842594074852336837868315323317356271512103807988152652701248590674038478688932104217849495315709534469355353329707545647462088186671101074346002821296339062568815879261472822989183436774922881327413180892718527867412147056581161359769565167297859308506249335612433175918925540712043072605626881975500936719802827113241766490516507303820407946653993206766168137989256207929037591681405004115023268430917560816002867057315545367737807443666944694625692072727670804791323219983585731564038159881037912318301282199595299797064248717161483476129060086895094087323073097663999443124166651272425186212760293417055979625197980784258547977279887965176973311090017097190305114006875775035794849361244013197403603282161793060352545400689923537319972795961418789567133487514828167612197083150451539873421845610485011539021133820727163395655895765222543619844441286278697540911885601951329948825452233247830160684601488741056736737116614718039215993715271879761491101089579204653012747440867333888102895179875757431767692955992902133811982740105647723417548628967152046320401881517685258057343016987749183784047550780349917365090740393655828584780105904148385835742392763800324105280406469955519599984780622579783830301490397788347728320278212735535499959641916782290598788599867969083701773757638174300270619424396681391608473698978725512392245217651964612628836198154018213154868745550145403224067503430819704507070754574970738499684778651509773824906129513180389570194601913632975590539585741162872519666783689043477236656302720837661207427486313861501578343453383058965926505908767981502103681133763948668339367067487866047555145497537616177488706013300979632794339961783981130091490526115443570719780636297618571946872671145833203933465237400272777233746352703694974555684629194096884070232416050548929074457294343446136575681707943483313575471281222677722534826340425021377769941345402885713324487591987102709501132412984900409656533989824064836979971500069780853365966721615886614426629515431376259285825180901050159417488269165335411907340408763458267404058960216022022083338257162985037307872885310676734537832879253089357667602825187294520651140643250653379887497976351531443321707033525996528493549363383103604164135139994128723678210948413187409779453146321168514561637140766440756323221570703482711570287283063934126697471556389161350583024762159464775016739822955832129239520869615147844977414681176330807355291267396582498489138879355541293507950601844)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3723874771756359772853804776524,69726994871912606463349824192791501453796648044999180080656672896125892861775165249389377092793252961,571203541823825927373393807633339936725755770537510763783690974402874004767974256679045628960928369327214,17201147286443001844329123433725040,19473212916945817529868936763194482,18905305500027971459281644912688243,388071239078751689385294965,23059662072136977555857764647288069954489891960,571203542124231707320638454369145879702823187683268418633207711627872122708112362162539925783570678922419,45676966701299251781500068820847607351629996113077,591068576146892770655671869786716157589736102683491304676837979072379669802291113174907959275348112826610313498574073,69726994871912606463349824192791501466961287277016832483516528249141750092212808839425999916113181947,1075147476780135128662683781695265503428935392427247702195149151846096688196203863926523478488391440514416,700482399175885653210298252422379993181732085902196090,69726994851541250596322967925281772117973844684447539454993332865998238982469832690179803029241445786,2572472060365145944134172219746638140362401308999906960495306727130930639707323595019541544216543879647428000875905400233,141578684861917543494212716291667541478,1955681369945882692842439972378876081899611877923892782620968024487427451368674513457279778288,19472896004294431820426746929135089,2986071227425027313056209937016257307821243504752256724682298783507332337485129672702361737132899087360339947959095508467,1780226579303145461505715548516101495251727652654569947762417782724459264767557748874308139631919133836661000926437539254629377883647]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 79511590441900677568575318107754940243246709322180197248737784966565890678292332515023795768916505120824394371677401467521070069425899793755972853688156114284433452263317884768612677269806280437348945304679873282337140140514021860092957086874254256019369449708852353503439278108718941988469877703662507720536765743829632399104610706142667535506175875425746747206398467510689124766618404448354991276637846208467217719486704857012443046515856911291248979362616931887805070124118887323405283483517840296520628457319869093716855824076956527152707702844898415012828758275917035901589046799960124082579788417439201009527375806587018554857708039486278978104358834599279281845252824344956679210942632824041619841776394947249302778155801170938907439853441203167912068771308747319836459912198496584704733879758946072618465908302314114538603978256373274684100622678145533737020333318180691982729178017081867870705229115803732763772416379673719545244425181206550866778784892784473866012516977948057922265570757542331111020185652404765997013853330340708168214127422402007731131953557540063308761043416875503918238992073582982619754629555236402141679681034106659877743872068085754408588081073500012771833281840563324885198288959890864473623589394749031393304329660361244033782767102694707142476546655847699066299285978649480344453306142656415295363310717247943740227793740259727603576012525564975379060562049173757486234463679317656387719114257929098869072761935813062940784125051686653220273260221330691074797359637408297387798438096335076383586528631700564990357279956526474166198593818850369362771231394034017566499342076637800477971537295518402490612993748266920676052218611597066031040641948684520352600705853305703179505479786702015776499911476916082428285383311691443828861767627590258661099375500591113631403892079841753738756083660077234427457116551507101787125766102035800694266242817620821618284245430915882137982215748273026697399194759440516740136460969856321727604953878336844539181042580765918838749839623408067042083245697185192253198391218412466875902403620764394896863354441589985933776719812087714155144149737566631827337724399489431323894723735138154781627743531852935443553598053398555637851981034677817522053897795719412134029609057821390654191560099869911077708611805367303461846482667802570591806809021239624969017246855856251768648438760325609406557328722573053897845034426463740251770115057943780363110702520350963743024441465810272086284248880093583471724885548337066141826892000055901535674568849390144465861367225876247458016650335289543981564418683123713612662502795842986146975563206560887429525738768183636273545407637971399537518610697558139485529211856802392153254118962344390946361517272622919757798283065891375052038567297095189022081182036595495712754098407165502921132615949012338383100275803504762742709807342975842464447913304315680597345360)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [5336372576848004339536720853429751893071827562934820989461699887799518776793919811900369069990093993592222515725126975020,8511596053700269343670632504682872925032204118268001412973498668693288904420589443177450146217562,9633413214947534332496290736611398653152967395943011741698812814069981779697556712224156864428805795610738278,135618089923703613646759004224525257843682112678472870456754832693482348026014230403949952400543366776,314022468031065672253634534379465047277806290730947152352263945664161353654192186361560140023027918605947566496530117,51227060041303093447409706428978271416168444565043086096875263,4679299417354912230032303105404172043876372622089787808958340626938625049332062074866840003109101147860877158,127330231023929800560812519004338265065370098999434583899959795714287970340727078640533470,126832664776050024731963217937448957160038196556692140950342607324637464097409099853053932,126832664776050024731963217937448957160033446408750982766736422003830504211165419151671286,69726994937104223394008886400065460572459068305466115210450697240318716438813919998164984326841090047]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 4578350338426159688758611696850220072663232831251570506689436407161590483819439143257148472085974254736052614516066680800499230772373976711151052806332048571383935205811512204782244845061420236292154830159346084386315709750690303137163762573049400187171720598556628538902501694665301269002736625376909179940213133249542476453460865316645900906215607152705313226454606161318564045655817398422053557754384173925200775666584938267990249644328556716742291937017916686749308754489498297592395090696266891600407697029429946198515738425926928573959611785300069874510329082323797795921893564275612724958123711740983987123230805890532330226965737615048272645611812257496977738091353759312301271462252193568601849372457487510574917491923703149654158733943042221966117806026844272316756568891819797186006016066297362199749847218886532618538980574747389046102872609095634740785093081902122520044321723750561240757948171341531386058962660316179021568237166438072307186366739470797809650990212799691115019352317961511250547679699857991328487930136103163279839436056626820931800399927389004863220950361349672385539337787509269183451523035440829216011470347317742066273819865764920346804261396645502347225453074602611812120602791686777611402379991226225306753342407715482430299297951193972655259051635018183206322912223564906432366719081360658888301334347114016229756786077769873134586734263481900038320824069099487497471066778578143515371649141980281901667871610985774133848872239198744018697964933653089530551051816578799232735144370655038455526136138191878199702228163715082321763591005447089098761080655317693288634513900807503568587124898706319420339313629432640294439156232350061260320344059803378289720490162541608354532435337700657322581713684551960510140308261275774747143886114748100632461069240121148668801706350279457962489528161081677432287274063528352937842890717444150029552313646671047072023323739367048894187274875735611682995631830851221435447449855729795827583816301530347789496002644108962712220333908635924606798643992405077513366031676832167612694866622892930250806731762392685833967135888474935149163105933358436229105180182676504771921018803409162178523069068899029445697375449623714391996300108340006681650812087026920335222016077575764083225137569602943188980612500058269186905805253387125754022033156884864787326307555873644880895416637759684320459099809796972120397672718057433943347611106540998822210791242285093477775610129765868161491668161074321575040134437530803486590589822949331124740163710425674452515335184284234790243167722362747745167410562458673506576602226006344194421628433582787703938537486005966723717371505007420142653635505100880989887426647156900044300755825794139775186402483601214462130495522320577515615321072733569233022881690327578412388129154463981261082273644453386371883073289866346258205)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [15482503024420169034663478752129999653324395313568235201017629639139105518534504071332,1039013190209667062998098040385529195944702201957983851263318360685220284220452317253028921552,3179286331607538891971055370459,1039013190209667062998098040385529195944663288746049883431858338531077701697767305187237675330,53119277691167084563875596623573958520958067587550861648918245439345967532,1039013190209667062999313125190047809414759526602317122333578500174001030124901973985658520021,16714369459580958693520917608546775,1206008855033136126133775885920243282652931251330463574274644420254316785603400685931722818015,607225935806454333432774068321400939414833440452202677471411290605,8511596054197592580084945367373872458065230152003899620476053042894214537343847396640147288211955,7318754258773400642343067750443375127145377966493453410945487508020447569506948046312396270660347396600294751538785462287596598544158910615451246439009876034047]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 29722421241351165628889596003987211244965832250303633605407657728093022318433437060545647127300761068364945713317475586982127953704802224063194586454632655460889242771637656890582765971551811779301432609295783146773085937055608919628854901550840262813663054100690310576247075703311791817815509932236303470212612243456516098928408400964617192831016549913696820420426792386702265007246718941605052956658083867241840354623868558668086483626488248231552088064160585731546000652683464341078874514947461781909011051408501268916787630188176510054437640870527447435257513346305198240408033455324648404999154814870213330318990150007645778888267789756695864432386016879017434423407039034271738172569266519408828099509006717291211025852279105346091923287060174235607609984873507898247424210461142491728956611245376835757964820280012612244065765424861250751841745654391659101294568036454099487630020506030790864443884933607962564711545498001663901520224231824940189027007372032247274069292545251815442719897424867226719084650362699904540036142508257508186105761822855514187898243512333641503048509887252016238016845736817763339501328519010293089238981790479021963323119003980756492599636330541253413622362151015857168294997481894063224132245783586150122548894005410033732509159769784876106087191294231238672381687364365934959033980500975981028235275207764861591710782489698919211943068810855865306440557837739005415851556325050267149359405705013457079228900735873707846989643499519550870946839671738637681937744719189165401353243925260650066474454102459545942160793226365722457364615223536251824826087656777312837368771512992121344479154371076070016320117280744273964954229814224517113635832720788702126581245121352023782416293549430612979147746857839184036687512455387659650532164754794450776842441688122953530404023718856820312151197457614821502753958146624695303457281613513745046943344490779421019624399064129051876896692222337527606221627745884026857769237742994839906342846321831365439873941567525181693139341444199138897659309929654088915847583338842065399302615559588042767217797183752135820513192941278415894351272531700774079960678876230305578702618709582980639246313152849075492946758556446775080060555723857061560078669231903100726833591434678750421303466952974468314947488270822073167652658461156480406348522415413216415007962016289871454436851190461018401441797675875834291741545958285374247182372541351607932599185184859389518095351106095508613916062944241097417407880473585745700130561365819264646995727216349794712536756611130945155747043272546407053788159949418944083008427683977698601145624164273694061128635871748115159175111728959735377989212616331178235829045599375560587505375659192153879426254248017485390504978566349363486144590639356850633443300)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [8511596051213531655893041497812974950289358845025759140121307084195672111475230333367682555036198,126832664820515998901135014695499169426838780364508042410060606755025593979558197532410469,8511596051213531663308258337487044121281635085275492682243078805451597255370492165726649370919549,8511596053700269343670634934205456404275412986852465637578428879620194156849092456894200276959880,109644454175802172978515344767106805057157426884660578939816441181564534452649696565305301510257754791,140914881526511388434438034954111992515,5890275649404327467746945392384087929452891175202555907623360260888149579593887614639084357660213664528057046,69726994851541251264322903575690892292242140370346494528855651987927148035036529270631937797160813286,571203541823825930357333255739359198500519522706236202775949478872619376375371164841333714150689895203573,8511596053700269343670632504682872925031860821307184494276435791806124531235696005025789137502999,492563410275735563600075088579722692653717449585610720992051110461961770920701641097203813956084320933734505628418969,29142412446771629410121666588831442774699589620366596443086214420288264073713690428333,8511596051213531648481443160927571911408479014547443476220179759808253348139683314661370871530495]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 359886469753267645266228830776011548129085184700897830965738490364538422869129015914979688566890074924066539216180355766399767465780871320862846626234578312602461497136217430564098304687442776944425852665304388125742297506713389020269907880584257100696191495117327815015621598744424279272126958202199469934736922658465918191378470952500003818206738579713278671069242235291167300361445007078502537977416930649886364174973393461888130342335543518653398505920144124043839401178069376786299484637316521869819909597204142568041871441198182174094226862887321472624989062617985669646630929887787981293827602100043232785736948804617792292338782228853314099100283562973881217686872223274431661848662674395366317720279114340546411659243483071848277305467670044138297897680970528906526872272635608104280836381110886701724814332195412511255432282649152536536605914406038744698942129758782710684933790715740406715595688633803299049390975300865886720160435398539670450137775573672186311967199262618969408044989140836524573884617383129697234563169924949697807784875281193476878880063286961009168139826690772340493866992574787218083892835507435745340983301263395842411776351925968546989814831176623894245332054456915181280769968235136417541909549639526135276236207852910523581395205998814896147588954449471135483209759571574883520478825275880431642697516104249830821146675081746940192731443632504886373756226316191315607143610910731997277243109475149531496240414159652402908244421200536744438964802758832882362202357186243713226486781816428728263821816789853894217443230131061961085912991465556340516619426766395749422823235083727036631534789500235097436285686916437565197227027891253284933188040419864947120326050083909814951906002661772931282758151888007411096091826116154869226722864872737329417555496179200424029416817863207390554253231213888344995669032843418585010871451937822495446558944463615268893189426257683801064489440247748144701121605490902816710601212354219961125356405789962379647822217188146850559036521335471835183544255386891336536594771429395771389200403529792132530308826517965462873266311968211237466173066212944971659696986735465669945445698537484660043738732397395734689990920003455202145663929614786214808612228895700195971594158967871323279181203726414892290066957282480321788719853858526137904779297285677823081043102510355256169690060044617467805930041690636429796767812542504964979046592380417742283324949608921782582394985910900433287087157881097476531628628721928267071057197505441195364014280584124528437813674417683777142596562532061520879018469156253555931314022350299268182571951190783882332332875411096020302411290686175222581620187565456413787930728996413470346452060801411389006252364919582796085748610687385411902611036908422247556894990988344044587355357985636412)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3138925056327962113469850160659351575793254524898924577903,15482503024420169034663478751982871094262059006278315000378897276276381513762767750411,131243555083031928993998610543997673875815683692993423247866653342944585459058458928658770928427189606,1075147476780135133139078769314296044553871786488549728739398518814967045028657940085661044809236691928425,8807605888943898687455136931917554856667513117498778373516126290949818627719609283950928568295973611496392091,231612340848789254014905946010175172892350636852411911044520021613468937930142,2662017449843000879152554893353217153098733519185140668693678958127945111367021677018046601116891680302396608530114591275764682966527]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 21533926564091519075589360255180742531418477681975737304687044013794602989299128496682631308499851154131344063095321397941619717711694309077494177651191237427124851616322430471521357450466252820199038718422464023526948343621911549410532462735116889406442438862620443641811061273348284443020616833519875398173402751517588438855293454823542767481554906170968936556883423212352315979282653930027551571417243505991793490235283917184126601379555848682121371632552409540658748067561578299854837395035388248860540019803751015316794215567188095100606307107009734430300935347384047848019056358352421301212177077926780285849830643305001574165277587813735725444144733863400128438844670596296475454666591406423927826169739427463725413108011140239543343361631423474136821866750802500320848101961593604667839342048557849812061711435219984142375322069089261347560628125329323028354023530427373801175867231868439478099919035649641332616514581218065116042978699797784926255393126557834507694336014216904263761928504061256463537420413949903181145509982105487569047346444170723625640884386612944058377674117174819643065598103759625229054211086972337477848522160714893793069241943915697874539911508076507392794335623241038065377825203213850391715252685927079061028304729071423454855452872194910820851807823009400447192097014944997029287690084449939128191960832457821995097298799394157148474256413141056108094964580735808983993888214086426798524529558822789169339162090679990889662134434081821007169705941497279894861510469048302559841702272414661168751908246210451287326679370920495252920967989723679342366258282753724473510334004773879269679039652322775075745961298591907098382688599590160218066698854175875239393639534194553885052479062731735298987044664581170653182768639633808347486093130841953411826065347179726216386563914802698017132980940338297469592543953522031846974370862992335272924752724112983127813066266424428567422216562071701901203207609857005579887467736095733456465529547294365659339615290852559487820289313180029756604637870308832772035815020205187612910280757864226040307227609285090851801762726463324132165876201223920372405278305008630805943267470937215941715680139008903270577979063603844133226952528399876823654246839847693421266672610876842497248819361262281672649445693878302177785066107240746931578634523640142161473498291612021387838578172871128899121877173167731002572223727318912788714462890532156802953230567962252931726256480649680511689749877970480478936644925320316259758036318881934438125172488795178518483250030265050843308746171771151832652607103295987500159169549193302344104946048896183784552679431213458617015259589774511115733418618481424856628244438446437801790557833765078911126705096909679191911015377171587261587933430416)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [591068576146892772843089476716990766094773514029015535251028162029325533250504992335077371162459872452231440789259958,15482503024420169034663478751982871094262059006278315000378897273324578183004591081214,763332814873854819744266482560940081240861750221129480,738882773542557893762680046740366691832086455606940248961875101452,36348613619248819002176310619424533,238730635979722008403618173854817230267949523624220803638863588671542086879447888469018440,38944752108731390950274806880159614,1955681369945882692843654976341399691896149067919060399290585224082095896528590541964227758069,1955681369945882692842439824090939278289452765918612200407279805543880441794919052034160314364,1955681369945882692843654908895457891759510095313093412635723551128845475094411446010320635902,16020941782596671019782458682194052997972048419754430919118514278730881522628934070200566523480063]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 871038215687263667675051335573788903637229408621210181288163415670204716555345569853640270841659557879402714514704349952471568781720877389176730149453742283061685305618127325186837638943856012573567681913637370042833195763500168829328079551892172658736180895380673573196050425959656666243437256590041623579947061513988640108509857185860361047030093631721215463386845294516810387136374786717243696803917298444603931649340950778142009019388346212718754971892899619019019460019885460405634352491332549487462546852804796731471186545330598685976525754181978186941524226668539111703252846343488731889722043197300173810400378319288068725534033559370372500147244517197961166781695291421555501193653059659071949260840755209360741258386530789359233376334606932192356624069487874587038993313507497273979512993251271654818398597029102964724160135530196563314347258586590269912707119269841305734600554210193240625251894616131447610681516965923159806786960223237081692087904160408444516867106131510170619836753549885979790575055610406075961400637959520725313632049772589705958096352155887979875323491748600521554499352947264608468054759717873300663222741840799411019915630972542659686854310857327304981898314972222874833825476417844277233519941227493212392490066506919156138717039850566288913519550500942988420065831270529817257358106527216406217675458759492396561127177581671769479360717243912683639255245133887451749471594943747866505137739631920322327784716189499634950277715702761789173329539951411096581127110487377202533339396922796355156013878171636021404688023154150773053360078326004774789285750434960052162614768186046624098404008541619827048012070708696252782922523647332197698099185648765566689184584398280450091906850777502536679706543531948131281237985821907279568537055991825260771567990506221990744997149738689093750825144609022352781975140838735125485917655036557232064564228138142186396509566163434797661516271316283981337165299095802374796054193690487747768932850068970070691022173777307062232341317503535531084728605841208217411501847144242322843100628711408484017799578100965283575884184567873224652547147126834405210150061081029982419399251809528737951215052674543817424327296492903496355704830971342052760457889288968625137453303688454539787372553442704073346529252964188724108702450900380381676629788774160597785170370148617500823194070258731383937640141156823310805971673563399397197822885691879727841058551675643288985164414089112174201349260507841069329411045050018596060053036963992177624379868452352047900868392674664705747362741796941250993110485371781433654666160679824443546468403287817683673094762777668354458599491938368564283582580597016568854919831627184926707355726756559441796586669664939952825159842727264107756811836711180302348537500463049438528244429189291828)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1889953982473165165364194183591659069123786499789833374069689608560129172729612417]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 130 s28 18432 (Replay.Compact.unpack 130 18432 136172334621530931254281924399103863930704320387210806347389958019286401925097049743307387886196363499814038240598172108545883378944437589225418944355321148550486155331844302835060006281846111847166479749714756236582923304514045516254457839880041645879145945566245550337248659638529161877537487011112935625550283864139500918547349290675359776127219690165654047349521088522036166234637676025124995887525603241218031442580202077395133743680635660143278008830276531556248480520462632433698884187997860176259617050452029012289442121069992828804303868095905563232928940051667257669282107612828459242342982450788573552674902200053096268395636298526364858004043403145717363988931613260965683968580024995402647585758497)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547676923698704154584597333366092353524824590063552595987459756272123912 := by
  have h := step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))))) 18561
  rw [show get s29 18561 = 61514547676923698704154584597333366092353524824590063552595987459756272123912 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547676923698704154584597333366092353524824590063552595987459756272123912)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b86 : f 86 = true)
    (b100 : f 100 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547676923698704154584597333366092353524824590063552595987459756272123912 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547676923698704154584597333366092353524824590063552595987459756272123912 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=168 ∨ z.val=173 ∨ z.val=201 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b60,b61,b62,b65,b76,b77,b84,b86,b100,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b100 : total t p u 100 = true := by
    have eq : total t p u 100 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b49 b60 b61 b62 b65 b76 b77 b84 b86 b100 b112 b113 b125 b127
