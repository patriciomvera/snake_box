import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 72020360486915))) (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37935634227203))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (leaf 4342021))) (.fork (.fork (leaf 8246941245443) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4210951)) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 18143619719177)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)))) (.fork (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4227349) (leaf 4342037))) (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 18143619768329) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505))) (.fork (.fork (leaf 4342041) (leaf 85214231765019)) (.fork (leaf 85218258296859) (leaf 85216110829595))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4292891)) (.fork (leaf 4325659) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 4325661) (leaf 17044242358287)) (.fork (leaf 34636696870927) (leaf 35736342700049)))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 55528894341157))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (leaf 56627600613383))) (.fork (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (leaf 34638307647527)))) (.fork (.fork (.fork (leaf 4260135) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (.fork (leaf 4358441) (leaf 32438747504683)) (.fork (leaf 737863646672391243276268879882) (leaf 4210987)))) (.fork (.fork (.fork (leaf 4358443) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505613) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4292909)))) (.fork (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 34637770743847) (leaf 25841409253391))) (.fork (.fork (leaf 34637770711055) (leaf 96211495673871)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 35737416605713))) (.fork (.fork (leaf 32439284441139) (leaf 31339772813363)) (.fork (leaf 29140480991253) (leaf 762625470141591779518863147028))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)) (.fork (leaf 4243765) (leaf 4358453))) (.fork (.fork (leaf 34638307581975) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (leaf 767577832769376733023948816406)))) (.fork (.fork (.fork (leaf 35738356228151) (leaf 4210999)) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 31339772715033))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (leaf 35737953443865))) (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 35738221977645)))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (leaf 35738356244535))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 34638307647519) (leaf 792339658304644127970357018656))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4399639)))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 46734412128261))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877)) (.fork (leaf 4227397) (leaf 4342085))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391237) (leaf 50033081294923)) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))) (.fork (.fork (leaf 4211019) (leaf 4391243)) (.fork (leaf 59929625501773) (leaf 51132727140365)))) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4243789) (leaf 4292941))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 4211023)) (.fork (leaf 53331750412365) (leaf 44535523155985)))) (.fork (.fork (.fork (leaf 64327403610181) (leaf 48934106603545)) (.fork (leaf 53332287332377) (leaf 851768033450251791294591041608))) (.fork (.fork (leaf 4276569) (leaf 4342105)) (.fork (leaf 67626072629275) (leaf 68725718605901))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725718556749) (leaf 68725718491165))) (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 124801751228515) (leaf 124801348558915)))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4358499) (leaf 64328477483107))) (.fork (.fork (leaf 57731139264581) (leaf 65427989127267)) (.fork (leaf 57731273482279) (leaf 65427854876743))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112)) (.fork (leaf 891386950410734484999266664520) (leaf 4260201))) (.fork (.fork (leaf 4276585) (leaf 4358505)) (.fork (leaf 67627146567755) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 4334095) (leaf 65428660183091)) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (.fork (leaf 926053502972490749277473914966) (leaf 4211063)) (.fork (leaf 4301323) (leaf 137997098901619))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (leaf 70927023841403))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4235779)))) (.fork (.fork (.fork (leaf 950815326183454877938036244544) (leaf 4292993)) (.fork (leaf 74225961426947) (leaf 80823031193603))) (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 108311358775427)) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 91818415939715) (leaf 91818818592899))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)) (.fork (leaf 128106594902153) (leaf 4456841))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (leaf 95117487743109))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4407695)) (.fork (leaf 4489615) (leaf 4571535)))) (.fork (.fork (.fork (leaf 88520417992841) (leaf 114908697059465)) (.fork (leaf 79724190703633) (leaf 88520417992721))) (.fork (.fork (leaf 114909770817673) (leaf 88520417943569)) (.fork (leaf 990414902064831194602836918288) (leaf 123709085196433))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136283269) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 121506840682651))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 123705863938193))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 141302345244833) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 96218610196615) (leaf 127005338443943))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (leaf 4555175)))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (leaf 4424105))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 131404458746023) (leaf 131403384938639)) (.fork (leaf 131404458745903) (leaf 131403384741935)))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 97318524526761))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (leaf 4440501))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571573) (leaf 106115288703145)) (.fork (leaf 136902151184565) (leaf 136901614280873))) (.fork (.fork (leaf 136902151184553) (leaf 1089445269836591205483652775992)) (.fork (leaf 141303955857593) (leaf 4456889)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 140200686117039)) (.fork (leaf 140200551866543) (leaf 106115691389089))) (.fork (.fork (leaf 106115557171361) (leaf 106115288670369)) (.fork (leaf 1109271653573455062324326301760) (leaf 4424129))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 84, 76, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)) (.fork (leaf 119311307448517) (leaf 4440517))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4506053)) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462)) (.fork (leaf 114912858284231) (leaf 4407751))) (.fork (.fork (leaf 4456903) (leaf 4587975)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129071441495734758279361364040) (leaf 4424137))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4489675) (leaf 4506059))) (.fork (.fork (leaf 4538827) (leaf 131406606491847)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 132507191877839) (leaf 140203773386959))) (.fork (.fork (leaf 4407759) (leaf 4489679)) (.fork (leaf 123709085573321) (leaf 132505178595529)))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (leaf 132506252353741))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134705007206597) (leaf 1158778375661147563935220793428)) (.fork (leaf 136905641107669) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 136905775325399) (leaf 119311441764553)) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (.fork (leaf 136904298930377) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 138003407790235))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 4424157)) (.fork (leaf 4440541) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202699579599) (leaf 123709890896033)))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4489697)) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 133606166782051) (leaf 127008828317795)) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (.fork (leaf 127008828350631) (leaf 136905372803303)) (.fork (leaf 132506789404873) (leaf 132506789404841))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904835915977) (.fork (leaf 128108608430249) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 138004750229731))) (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 132507057823917) (leaf 139104396091565))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773485231)) (.fork (leaf 140203773452495) (leaf 140203773452463))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (leaf 141303419363565))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (leaf 136905641320661))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 136905641205973)) (.fork (leaf 136905641074869) (leaf 134705544077493))) (.fork (.fork (leaf 1238016210652010589123188785268) (leaf 4424181)) (.fork (leaf 140204444672243) (leaf 136905775538391)))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204310323415) (leaf 141304358969591))) (.fork (.fork (leaf 136905775554793) (leaf 136905775456441)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (leaf 140204578791611))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (leaf 4465183))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889919)) (.fork (leaf 140204310388959) (leaf 140204310388927)))) (.fork (.fork (.fork (leaf 140204310257855) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (leaf 4432411))) (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358969537) (leaf 141304358904033))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (leaf 141303956250849))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (leaf 1089541)))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1286173)) (.fork (leaf 1318945) (leaf 1351717))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1777753))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (.fork (leaf 1957999) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (leaf 99515533533201))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 138000454344751)) (.fork (leaf 138003004481621) (leaf 138003138699351))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10201686040) (leaf 11677319179)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12214951990) (leaf 12886040640))) (.fork (.fork (leaf 548875) (leaf 1138755)) (.fork (leaf 13422362635) (leaf 13422911560))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 32 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825564750) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 9866182672))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (leaf 113259361976336))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (leaf 10201751576))) (.fork (.fork (leaf 1335443) (leaf 11275493416)) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1597587) (leaf 13422977096))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (leaf 16107331696))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 16 1 (by decide)),(jointC h 8 1 19 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 105563317338136) (leaf 13087473688)))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 131951596797976) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12215148598) (leaf 12886237248))))) :=
  ⟨⟨⟨(jointC h 11 0 16 1 (by decide)),⟨(jointC h 11 0 19 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩,⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩,⟨(jointC h 11 0 55 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 548899) (leaf 1335363)) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (leaf 105564391079976))) (.fork (.fork (leaf 11274838056) (leaf 109962437656616)) (.fork (leaf 113260972589096) (leaf 131952670539816))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 32 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩,⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 35 0 (by decide))⟩,⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (leaf 117659421818926)))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (leaf 131953475846196))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105565330604086) (leaf 109963377180726)) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 109964048269376) (leaf 113262583201856)))) (.fork (.fork (.fork (leaf 116561118134336) (leaf 131954281152576)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (leaf 16107044931))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107724912) (leaf 113263120072776)) (.fork (leaf 131954818023496) (leaf 116562057658446))) (.fork (.fork (leaf 131955220676686) (leaf 131955623329876)) (.fork (leaf 131955757547606) (leaf 2236427)))) (.fork (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2433035) (leaf 2433163))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 3285131) (leaf 3481739))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 4071563) (leaf 4137099))) (.fork (.fork (leaf 18858770448) (leaf 19127205904)) (.fork (leaf 19932512272) (leaf 20335165456)))) (.fork (.fork (.fork (leaf 20872036368) (leaf 21543125008)) (.fork (leaf 22348431376) (leaf 28522446864))) (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 32280543248) (leaf 33354285072))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 13 0 (by decide))⟩,⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 26 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 37 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891155984) (leaf 34293809168)) (.fork (leaf 2236563) (leaf 2302099))) (.fork (.fork (leaf 2433171) (leaf 2465939)) (.fork (leaf 2531475) (leaf 2629779)))) (.fork (.fork (.fork (leaf 3285139) (leaf 3481747)) (.fork (leaf 3530899) (leaf 3580051))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (leaf 4071571))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 62 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 21 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137107) (leaf 18321965080)) (.fork (leaf 21543190552) (leaf 28522512408))) (.fork (.fork (leaf 33354350616) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2301987)))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 3285155) (leaf 3481763)) (.fork (leaf 3678243) (leaf 3678371))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩,⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3743907) (.fork (leaf 4071587) (leaf 4137123))) (.fork (.fork (leaf 18322096168) (leaf 19932708904)) (.fork (leaf 21543321640) (leaf 22348628008)))) (.fork (.fork (.fork (leaf 22482845736) (leaf 26912030760)) (.fork (leaf 28925296680) (leaf 30133256232))) (.fork (.fork (leaf 30670127144) (leaf 32280739880)) (.fork (leaf 33354481704) (leaf 33891352616))))) :=
  ⟨⟨⟨(endpointC h 16 1 35 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 38 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩,⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 35 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩,⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 19932758062) (leaf 20872282158))) (.fork (.fork (leaf 21543370798) (leaf 22348677166)) (.fork (leaf 26912079918) (leaf 28522692654)))) (.fork (.fork (.fork (leaf 30133305390) (leaf 33354530862)) (.fork (leaf 33891401774) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 26912129076) (leaf 33354580020))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 20201259062) (leaf 20738129974))) (.fork (.fork (leaf 21543436342) (leaf 22348742710)) (.fork (leaf 22482960438) (leaf 26912145462)))) (.fork (.fork (.fork (leaf 28522758198) (leaf 30133370934)) (.fork (leaf 30670241846) (leaf 32280854582))) (.fork (.fork (leaf 33354596406) (leaf 33891467318)) (.fork (leaf 18322292800) (leaf 19932905536))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩,⟨(endpointC h 26 0 21 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩,⟨(endpointC h 26 0 38 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335558720) (leaf 20738211904)) (.fork (leaf 21543518272) (leaf 22348824640))) (.fork (.fork (leaf 22483042368) (leaf 26912227392)) (.fork (leaf 28522840128) (leaf 30133452864)))) (.fork (.fork (.fork (leaf 30670323776) (leaf 32280936512)) (.fork (leaf 33354678336) (leaf 33891549248))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2433091))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433219) (leaf 2465859)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (.fork (leaf 3481795) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3743811))) (.fork (.fork (leaf 3743939) (leaf 3940419)) (.fork (leaf 4071491) (leaf 4071619))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 21 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 18322358344) (leaf 18859229256))) (.fork (.fork (leaf 19932971080) (leaf 21543583816)) (.fork (leaf 26912292936) (leaf 28522905672)))) (.fork (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 33354743880) (leaf 18322407502))) (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 20335673422) (leaf 21543632974))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522954830) (leaf 30133567566)) (.fork (leaf 33354793038) (leaf 33891663950))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 30133616724)))) (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 19933085782) (leaf 21543698518))) (.fork (.fork (leaf 33354858582) (leaf 18322686064)) (.fork (leaf 18859556976) (leaf 19127992432))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 13 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933298800) (leaf 20201734256)) (.fork (leaf 20738605168) (leaf 20872822896))) (.fork (.fork (leaf 21543911536) (leaf 22349217904)) (.fork (leaf 26912620656) (leaf 28523233392)))) (.fork (.fork (.fork (leaf 28925886576) (leaf 30133846128)) (.fork (leaf 30670717040) (leaf 31073370224))) (.fork (.fork (leaf 32281329776) (leaf 33355071600)) (.fork (leaf 33891942512) (leaf 34294595696))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 21 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 72020360486915))) (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37935634227203))))) (.fork (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (leaf 4342021))) (.fork (.fork (leaf 8246941245443) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4210951)) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 18143619719177)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463))))) (.fork (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (leaf 4374801))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)))) (.fork (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 4227349) (leaf 4342037))) (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 18143619768329) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505))) (.fork (.fork (leaf 4342041) (leaf 85214231765019)) (.fork (leaf 85218258296859) (leaf 85216110829595)))))) (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4292891)) (.fork (leaf 4325659) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 4325661) (leaf 17044242358287)) (.fork (leaf 34636696870927) (leaf 35736342700049)))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (leaf 56627600613383))) (.fork (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (leaf 34638307647527)))) (.fork (.fork (.fork (leaf 4260135) (leaf 57727112241161)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (.fork (leaf 4358441) (leaf 32438747504683)) (.fork (leaf 737863646672391243276268879882) (leaf 4210987)))) (.fork (.fork (.fork (leaf 4358443) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))))) (.fork (.fork (.fork (.fork (leaf 95111044505613) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4292909)))) (.fork (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 34637770743847) (leaf 25841409253391))) (.fork (.fork (leaf 34637770711055) (leaf 96211495673871)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 35737416605713))) (.fork (.fork (leaf 32439284441139) (leaf 31339772813363)) (.fork (leaf 29140480991253) (leaf 762625470141591779518863147028))))) (.fork (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)) (.fork (leaf 4243765) (leaf 4358453))) (.fork (.fork (leaf 34638307581975) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (leaf 767577832769376733023948816406)))) (.fork (.fork (.fork (leaf 35738356228151) (leaf 4210999)) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 31339772715033))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (leaf 35737953443865))) (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 35738221977645)))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (leaf 35738356244535))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 34638307647519) (leaf 792339658304644127970357018656))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4399639)))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 46734412128261))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877)) (.fork (leaf 4227397) (leaf 4342085)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391237) (leaf 50033081294923)) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))) (.fork (.fork (leaf 4211019) (leaf 4391243)) (.fork (leaf 59929625501773) (leaf 51132727140365)))) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4243789) (leaf 4292941))))) (.fork (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 4211023)) (.fork (leaf 53331750412365) (leaf 44535523155985)))) (.fork (.fork (.fork (leaf 64327403610181) (leaf 48934106603545)) (.fork (leaf 53332287332377) (leaf 851768033450251791294591041608))) (.fork (.fork (leaf 4276569) (leaf 4342105)) (.fork (leaf 67626072629275) (leaf 68725718605901))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725718556749) (leaf 68725718491165))) (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 124801751228515) (leaf 124801348558915)))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4358499) (leaf 64328477483107))) (.fork (.fork (leaf 57731139264581) (leaf 65427989127267)) (.fork (leaf 57731273482279) (leaf 65427854876743))))) (.fork (.fork (.fork (.fork (leaf 891386950410734484999132217384) (leaf 891386950410734484999266435112)) (.fork (leaf 891386950410734484999266664520) (leaf 4260201))) (.fork (.fork (leaf 4276585) (leaf 4358505)) (.fork (leaf 67627146567755) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 4334095) (leaf 65428660183091)) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (.fork (leaf 926053502972490749277473914966) (leaf 4211063)) (.fork (leaf 4301323) (leaf 137997098901619)))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (leaf 70927023841403))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4235779)))) (.fork (.fork (.fork (leaf 950815326183454877938036244544) (leaf 4292993)) (.fork (leaf 74225961426947) (leaf 80823031193603))) (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 108311358775427)) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))) (.fork (.fork (leaf 4538757) (leaf 4571525)) (.fork (leaf 91818415939715) (leaf 91818818592899))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)) (.fork (leaf 128106594902153) (leaf 4456841))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (leaf 95117487743109))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4407695)) (.fork (leaf 4489615) (leaf 4571535)))) (.fork (.fork (.fork (leaf 88520417992841) (leaf 114908697059465)) (.fork (leaf 79724190703633) (leaf 88520417992721))) (.fork (.fork (leaf 114909770817673) (leaf 88520417943569)) (.fork (leaf 990414902064831194602836918288) (leaf 123709085196433)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136283269) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 121506840682651))))) (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 123705863938193))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 141302345244833) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 96218610196615) (leaf 127005338443943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (leaf 4555175)))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (leaf 4424105))))) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029)))))) (.fork (.fork (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 131404458746023) (leaf 131403384938639)) (.fork (leaf 131404458745903) (leaf 131403384741935)))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 97318524526761))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (leaf 4440501))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571573) (leaf 106115288703145)) (.fork (leaf 136902151184565) (leaf 136901614280873))) (.fork (.fork (leaf 136902151184553) (leaf 1089445269836591205483652775992)) (.fork (leaf 141303955857593) (leaf 4456889)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 140200686117039)) (.fork (leaf 140200551866543) (leaf 106115691389089))) (.fork (.fork (leaf 106115557171361) (leaf 106115288670369)) (.fork (leaf 1109271653573455062324326301760) (leaf 4424129))))) (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)) (.fork (leaf 119311307448517) (leaf 4440517)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4506053)) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 1124119076801887445271303995462)) (.fork (leaf 114912858284231) (leaf 4407751))) (.fork (.fork (leaf 4456903) (leaf 4587975)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129071441495734758279361364040) (leaf 4424137))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4489675) (leaf 4506059))) (.fork (.fork (leaf 4538827) (leaf 131406606491847)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 132507191877839) (leaf 140203773386959))) (.fork (.fork (leaf 4407759) (leaf 4489679)) (.fork (leaf 123709085573321) (leaf 132505178595529)))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (leaf 132506252353741))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))))) (.fork (.fork (.fork (.fork (leaf 134705007206597) (leaf 1158778375661147563935220793428)) (.fork (leaf 136905641107669) (leaf 1163737994057491022557568221270))) (.fork (.fork (leaf 136905775325399) (leaf 119311441764553)) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (.fork (leaf 136904298930377) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 4424157)) (.fork (leaf 4440541) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 140202833862863)) (.fork (leaf 140202699579599) (leaf 123709890896033)))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4489697)) (.fork (leaf 4538849) (leaf 4563499))) (.fork (.fork (leaf 133606166782051) (leaf 127008828317795)) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549)))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (.fork (leaf 127008828350631) (leaf 136905372803303)) (.fork (leaf 132506789404873) (leaf 132506789404841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (.fork (leaf 128108608430249) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 138004750229731))) (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773485231)) (.fork (leaf 140203773452495) (leaf 140203773452463))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (leaf 141303419363565)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (leaf 136905641320661))))) (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 136905641205973)) (.fork (leaf 136905641074869) (leaf 134705544077493))) (.fork (.fork (leaf 1238016210652010589123188785268) (leaf 4424181)) (.fork (leaf 140204444672243) (leaf 136905775538391)))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204310323415) (leaf 141304358969591))) (.fork (.fork (leaf 136905775554793) (leaf 136905775456441)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (leaf 140204578791611))))) (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (leaf 4465183))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889919)) (.fork (leaf 140204310388959) (leaf 140204310388927)))) (.fork (.fork (.fork (leaf 140204310257855) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (leaf 4432411))) (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358969537) (leaf 141304358904033)))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (leaf 141303956250849))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (leaf 1089541)))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1286173)) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1777753))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297))) (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (.fork (leaf 1957999) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (leaf 99515533533201))))) (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 138000454344751)) (.fork (leaf 138003004481621) (leaf 138003138699351))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10201686040) (leaf 11677319179)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12214951990) (leaf 12886040640))) (.fork (.fork (leaf 548875) (leaf 1138755)) (.fork (leaf 13422362635) (leaf 13422911560)))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825564750) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 9866182672))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (leaf 113259361976336))))) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (leaf 10201751576))) (.fork (.fork (leaf 1335443) (leaf 11275493416)) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1597587) (leaf 13422977096))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (leaf 16107331696))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 105563317338136) (leaf 13087473688)))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 131951596797976) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12215148598) (leaf 12886237248))))) (.fork (.fork (.fork (.fork (leaf 548899) (leaf 1335363)) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (leaf 105564391079976))) (.fork (.fork (leaf 11274838056) (leaf 109962437656616)) (.fork (leaf 113260972589096) (leaf 131952670539816)))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (leaf 117659421818926)))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (leaf 131953475846196))))) (.fork (.fork (.fork (.fork (leaf 105565330604086) (leaf 109963377180726)) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 109964048269376) (leaf 113262583201856)))) (.fork (.fork (.fork (leaf 116561118134336) (leaf 131954281152576)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (leaf 16107044931))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107724912) (leaf 113263120072776)) (.fork (leaf 131954818023496) (leaf 116562057658446))) (.fork (.fork (leaf 131955220676686) (leaf 131955623329876)) (.fork (leaf 131955757547606) (leaf 2236427)))) (.fork (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2433035) (leaf 2433163))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 3285131) (leaf 3481739))))) (.fork (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 4071563) (leaf 4137099))) (.fork (.fork (leaf 18858770448) (leaf 19127205904)) (.fork (leaf 19932512272) (leaf 20335165456)))) (.fork (.fork (.fork (leaf 20872036368) (leaf 21543125008)) (.fork (leaf 22348431376) (leaf 28522446864))) (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 32280543248) (leaf 33354285072)))))) (.fork (.fork (.fork (.fork (.fork (leaf 33891155984) (leaf 34293809168)) (.fork (leaf 2236563) (leaf 2302099))) (.fork (.fork (leaf 2433171) (leaf 2465939)) (.fork (leaf 2531475) (leaf 2629779)))) (.fork (.fork (.fork (leaf 3285139) (leaf 3481747)) (.fork (leaf 3530899) (leaf 3580051))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (leaf 4071571))))) (.fork (.fork (.fork (.fork (leaf 4137107) (leaf 18321965080)) (.fork (leaf 21543190552) (leaf 28522512408))) (.fork (.fork (leaf 33354350616) (leaf 2236451)) (.fork (leaf 2236579) (leaf 2301987)))) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 3285155) (leaf 3481763)) (.fork (leaf 3678243) (leaf 3678371)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3743907) (.fork (leaf 4071587) (leaf 4137123))) (.fork (.fork (leaf 18322096168) (leaf 19932708904)) (.fork (leaf 21543321640) (leaf 22348628008)))) (.fork (.fork (.fork (leaf 22482845736) (leaf 26912030760)) (.fork (leaf 28925296680) (leaf 30133256232))) (.fork (.fork (leaf 30670127144) (leaf 32280739880)) (.fork (leaf 33354481704) (leaf 33891352616))))) (.fork (.fork (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 19932758062) (leaf 20872282158))) (.fork (.fork (leaf 21543370798) (leaf 22348677166)) (.fork (leaf 26912079918) (leaf 28522692654)))) (.fork (.fork (.fork (leaf 30133305390) (leaf 33354530862)) (.fork (leaf 33891401774) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 26912129076) (leaf 33354580020)))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 20201259062) (leaf 20738129974))) (.fork (.fork (leaf 21543436342) (leaf 22348742710)) (.fork (leaf 22482960438) (leaf 26912145462)))) (.fork (.fork (.fork (leaf 28522758198) (leaf 30133370934)) (.fork (leaf 30670241846) (leaf 32280854582))) (.fork (.fork (leaf 33354596406) (leaf 33891467318)) (.fork (leaf 18322292800) (leaf 19932905536))))) (.fork (.fork (.fork (.fork (leaf 20335558720) (leaf 20738211904)) (.fork (leaf 21543518272) (leaf 22348824640))) (.fork (.fork (leaf 22483042368) (leaf 26912227392)) (.fork (leaf 28522840128) (leaf 30133452864)))) (.fork (.fork (.fork (leaf 30670323776) (leaf 32280936512)) (.fork (leaf 33354678336) (leaf 33891549248))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2433091))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2433219) (leaf 2465859)) (.fork (leaf 2629699) (leaf 2629827))) (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (.fork (leaf 3481795) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3743811))) (.fork (.fork (leaf 3743939) (leaf 3940419)) (.fork (leaf 4071491) (leaf 4071619))))) (.fork (.fork (.fork (.fork (leaf 4137027) (leaf 4137155)) (.fork (leaf 18322358344) (leaf 18859229256))) (.fork (.fork (leaf 19932971080) (leaf 21543583816)) (.fork (leaf 26912292936) (leaf 28522905672)))) (.fork (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 33354743880) (leaf 18322407502))) (.fork (.fork (leaf 18859278414) (leaf 19933020238)) (.fork (leaf 20335673422) (leaf 21543632974)))))) (.fork (.fork (.fork (.fork (.fork (leaf 28522954830) (leaf 30133567566)) (.fork (leaf 33354793038) (leaf 33891663950))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 30133616724)))) (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 19933085782) (leaf 21543698518))) (.fork (.fork (leaf 33354858582) (leaf 18322686064)) (.fork (leaf 18859556976) (leaf 19127992432))))) (.fork (.fork (.fork (.fork (leaf 19933298800) (leaf 20201734256)) (.fork (leaf 20738605168) (leaf 20872822896))) (.fork (.fork (leaf 21543911536) (leaf 22349217904)) (.fork (leaf 26912620656) (leaf 28523233392)))) (.fork (.fork (.fork (leaf 28925886576) (leaf 30133846128)) (.fork (leaf 30670717040) (leaf 31073370224))) (.fork (.fork (leaf 32281329776) (leaf 33355071600)) (.fork (leaf 33891942512) (leaf 34294595696)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,2535586541190792238241093783581,43974660955555465882030788471492691,204715715923834479875035254791665914010,180786690887054981592196098807461843104,22717804197570936019325552790081704,42512821916204311943080085215842473,180786690887057399296261342489443831979,206045106109574001498458168018311352492,32886730854116157514563312765433374896712696565936,329669314529127012267222960764056244401,22717804196366732980586534314741943,22068687851214777970012097658523836,281815159094122286975633414628268478656,20771524945437478772865064742686914,230707052395235695695362812459315438093430742001342057296336972362869054214348,334986226591506927531424742891830644941,180781498580256658232740009300354928847,43567269502090665129625028923592913,1481004571746774251303190768474697601945811,20771653696034759424101890259423445,18905008394421788279857775110263011,186104251986542214742670987781759832293,15482503044322155551775736294206492610226100080237781069758592120628764680905111474426,196739373710084838569004015051107209467,22717804196366732980586532435136765,3169205089899514502266808701182,34400878286054996355003299541553409,145237709058,110339657988,281815159004971260743622292214492958983,319035490701483669729178003869753413896,24989711405599679413259709092335882,147387617547,2951377208353343733151826252045,149531234574,129667010831,139865002256,149533528337,129667797267,146311647508,159520016827088088620920342422063812885,42918648374063510722972253082226969,159516447083345077272912675471578501402,3288099320137791868688260272411,3288099321908733349556975440156,1484759985806680735895459857299617038740705919328588062,3268289863133344097525284802847,28337441763843861025057,303083537579696611855188474320744878370,162180745131974368052331511499049046311,40648345780556591932503439260586281,35569628338633139753259,3169281252668872079474821173550,1889952173221770801034053929552602931164916199187428310245511847924147315655414066,206045106109543777467506054760994902324,25962752021863400093065534578921783,19229546761166655046053559698624826,36749967911721569095995,196739374185455023761037313553412002110,24016036828635119678110564402598208,25962128087993308903481781278216532,14767050087532616235069524140888406,1355805923922294768842205877917144342499679,231612340956622458665009423320134855010791162722595408688812763493935553450345,329669314608361220000863099292069925256,329669314667782341296265542130132849054,3169205088866370713557492830639,28162481978540647987596103243505026372125040147972410774240858993145942484,165508114913033589042080036710906237402,28162481978540647987596103243505102599364293976057919128785487791514718697,230707052368204988314387277770793800493992296251549560852953784747308880237048,2193796950852674643373741424585772549926743955324637573213888519280389391451951615]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 114549388358088437630069008570896805741654942808469977880363433140588656511097101284990509254904426078696529902330193811990450497348143762646847690974821409761847629158040076388942291400698948180435736125228880102038121321178345071208405497408911735225379756971356070305654492648826091609000133809027637535276541978154471785294206187682989049545564391008396929187229846610337774582792977080949709858676826404774371351349274472535444286875958780520154779793348889777912460019231306241775291478359138069107701918626448949864360806555612041153550188259263151329250146061991475984795540588452820515319385484884027133427924030399857340407322446144035555137956432359150265499969217368338405101378286466461352377254182714661660967631209352954161055702938579587397736422470520331413276140072581407963092549433766571172559934802660446486446960837569846200959395353030635023804742733767031693431467416678520823661072703642507538542024346131195814678505226915484824194555414787464894405071584638804625519313527248833675329981002493855298049359314623549123277253105068731566240594730502157296500794507467220744506717809753117624037237335080481741742961904508259946288402010695541892973056277663991494389274306492233881861949172505628841590285314414393628804636142039103593998867177536682234787272095706453495967352564345957216610946882863047373838641861124828597219677532705934127366076654977592082284001583926727184212728747774354686890898346201399856998593618140542988874584569877554957279696067632420239528248548238654022162645532889363970135123298187773671476096186023571274756354685195414122913198176514626135567308308723872683046988382868689894781098317387996008649383805970777333506129100984464680344305248516523116985345435911207866131538746451587565161789245588452492481018651887918280626205381683155513073279284703244329857030640526825744920967096035259715088761512444174253789527485202685056989011140699574850351784421730472662675532456817951800488625119180234960470988441956641336046323173139671450387953170733868393717726772794051780829239631734277170247815688970546652086416514032014552985796259631229374249326820147554848733941203406383306751516253049957906814434600192311754198983050290501103919946155159865165342043052439111599171471283581250200247980825803515649638489019316415133003123505978997699528207206148474090306155567884767993454355332224843101346165839603585452176686792515594166440540063617029332588084384892822182191193582784310786436525087775810899979328882360225530617496886331671832130825611011693979447096017978190748787758816455385120990677677890367731121121837777362657873649720766401801254596692949497329601271100064681705059472288326255311283961961052705306002924591337455947918127289769159396285421732351823181659446429354407638583464030269867441327526259644660173822810208529199417207365180732601335243850062416574745408065646716920093601650591080912633885689207650986407778019958737240283407917289685384994959809315956239886206372521835288917462300548305281524622580275249285791632327946678466591698657158028121965338188698370800952874028469099248257390633826386560543586885944660354248363289087708407926598)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [26936109646286007343011323707789938,43162096766047774152942870219264627,186104251986539797038821883895201075844,43242750948432238402841872903017164,33207904783999414309637,329669314608361220000863092695000158982,4199373111202938668743448072967,285803329829594543882776625237187826444,4679299420636288975840981743883895477896236577580534516001360427919924098443320163290001104462595374683624210,40242836246231324739646833957540627,148459852564,4679299420635788317206820263336091818925876009092820169139614883627795097227869591510684436966379183522550550,34888101785837554388561591848637207,40891863459700451058728490971697945,2341300881777161219535163002771723456516891,149533594396,7405832655303098032860190200639126858159774909499028280094,827662427258572401453511522205702636180257,329669314529129430118844100839923421990,18590801185190351562353283476208465655939131051220962121787447117567259962788466395766458912183079,329669314529127012267078770800868201256,44542568424457712653901311507501866,2693952182760441666778899551023,40242826342711010456606833787802417,18323802805700237802053905762937271641613792985926380525544066916589482497065886327013588651316020,24502874109260193320881697697502007,24502874146735860711267074377716536,4679299420635888449750754223959366925286960259444859426810266567738919512627801382879081573982557173023085372,1644360053834124834132871930343378427253565,200734117808355358642840545602935657282,24503042583951422942627205405414212,180786690887057403723516010550748517189,4199373112531194322840518398792,5268800961895575607762986799950,18290428008263973582016486199102904262484477092991562313880038778924071080695952988652626080011092,18423927198009030462166175055738501269647146125638853112001728879412959813557243023029061210444629,45434994447018386152554990564086614,138791064407,138791326552,138790015834,138791981915,138792112988,138793423709,41944676733798531495709248820712286,5120248157181329974775091893087,139867362144,139865789282,42269195287456958222492404841288547,145238496100,145237447525,145240331110,145236661095,145238758248,18056804426210124041754528049666077627288454920631798929300686715611705031343306258260718390449001,18056804426210124041754530699990609499949806285858803417167081103068515798188695428493864601752426,146312958828,18190303615955180921904216906301674634451123953279089727422376816100593764204596292637153520882542,44218049870799285927118155486925679,140937827185,140938351474,140939924339,140940448628,42593713841115384949275560861864821,142011306870,42918232394773811676058716882441079,143085310840,143085048697,143085179771,143086752636,143087014781,143087407998,144158790527,147384931200,147384996737,147386045314,147385914243,148457952132,148461097861,148458738566,148459787143,148459656072,18457301995445294682203594619572868648776462018573671323665757017078371229927176361390023781749641,149531693962,149534315403,150607008653,150606615438,150605435791,150606222224,150605370258,18724300374935408442502972332844062663101800083868252919909137218056148695649756430142894042616723,42269848960903835281478738002482068,42594367514562262008261894023058325,43243404621879115461828206064210838,41945350216704183943947613135672215,42837994143311386508185462827783064,103691467250351550634766848806026089369,43162037289307330768059620097659802,42513000181990477314493308056507291,8762664557181212124314915003831196,120968510211652629891471774231115994013,44217594224227918884573400583508894,45191149885203199064922868645237663,45515668438861625791706024665813920,44218069680258061298283212308616097,34401264526974030852492955592594338,26936753373896771997326899487871907,2931508511770125558515583161252,2931520601028285667213412930469,37159692081219339868212979138925478,32291636424574613711617968346076071,3169281252668872081673844429736,3763492480381300689683561190313,2674044787859293618926168249258,3307908780684068547398021354411,3704068939906147500674024936364,2733473164185317259833700914093,4952064842608042356492755145646,4357781079346364821934611108783,2931567749578026538715247285168,2931509719957967308410813944753,5051104882929962842485103203250,4575694797429831507103957062579,215350837716757361801984392577199215540,3565412400770423373424914338741,3288099321908733349558586053558,3288099321908679299764377228215,3565412400770423369019350586296,4753999269073820613670764811193,4575714142308998702820921643962,4575714142308998702819847902139,4199315081582879438439014732732,4199373110022220940639400629181,4199373111202938668743985861566,280485769175771770241790212776003834815,4714380351523042100809141457856,3565412400770423373417397097409,3406956073380423191238185063362,4437086614293820249297305211843,3803107770711898492090389107652,3307908780684086572791647114181,3307908780684086572792722691014,2931567749577900431328611144647,2931567749578026538715785073608,2931567749578026538715784156105,2931567748397308810611199841226,4496476307207549781085215986635,4476666848432160529054062220236,24014927634359034497631122274653134,34401432955729768767786889899152335,24015403004544226530929624579445712,26936278003712760627722096963097553,38944762048520955777487549300511698,40891863459700451058748290502497235,4549711394572603867728902718383357571207631829,354244615838900883189965544579389297623,281815565128545608079776399151200637912,2341300877963929563555027906908830953804761,571203542558091852273659998187327096719112380715743787157251445035603420871515263004404792770046944449501,34238985495089327314007140776121311,285803330275256584802972368094839116768,147921341859513336150053100116569644724922407601664459259900123238728312409434029033488725189383525348,666203901988619735557019729984154198755974603037577179657657073607615630834421735105261573779596917286418417350448104,2232718262727535837648496365175992956442190086055927787159056466567978571821525915945134035946,36997413005813602061590891610772460,372203474579307724337596985681841820654,3288214172222996153545508918255,3479275619725248328983523385117586881175983089,329669314667782341886561352488838501362,329669314529127008725412001644814013427,2308634438761130556122412227288299329328117,163707363415856724000925370810305104239307542402040,2874788520043643710325391624171279861748729,2700651025758472939899007879572004011414522,2700651025758472939898860197533023278109691,150108592584296348074425602343687266090274170937231056397422612328558410200981708812417978565616833532,153389468671470865960984355684363698138303925083570875052061268238173339699780772697253248331151414270,827662427177422920939279895591293033157631]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 57662414536127917218740867219049014176227669661437368933555208114925635439492457475861836770977708109562069581590557094475118864393749838340967384168945273704034848999017672883490019470985244598687571480999600499709030931677644915174389735739900125290620482787307076815753587849526882365096408794685375063711921368836177601721134601025718613267258602706033429993994264509212022139073511503396015054270495285303681981896314500082643481101766984098915363899427598009705597424402795454259814319989065332496457899559263382967452563952722532923989312609038730952617077772099092399823294408159219753844296840864048352301186218343029225793778859114128289710035568672784325975844427235652790765115374950046830058547697843594046505554526435181834094917021631900439820420271393512526805603346861458116765220775169360903587016879997644737515928218005427569695078609082335830744380918891488470959283933508103691181456749250726822430589228243640680635515443863729314969383390973257472193920642032144010295045621363313143038668949572538825714197357796138263599657934663965437624508837034485181270431105952868597926847807987547970340111456017079788839117308906227764225338135314216631473260609708557640702985413938539614838547570628425461800415163311205925496099923706216700844310223468067973852419296941857406349911631811659399711446033087351142592485027602976092764347363842601453378032444354940105614510626188432212356005386491058103095320214108550870943762004301983886123766509416669122618499889660332573380872982522200642093831327685378334671200814433435916336328047632287250985942241360085270703729115036482434192670550189614120326864657418202236087657086119215904047844376772666935511476794010498632468156793725558227563081792818818417316922078489020754912743969182975152546936958030411017692712384099519837135066331792900855182622037549217454345843286153881789741831734826442388688652613335827042334118867554344056625209615319980895116076465867716227545300111143980627479630549240364109119386125019542104374527280418755926635388322500362988484642189332875998635412871268033984798813779523676863576385165528223956272647582863615032849158661272853912861119534296653315653712972597903230530518186589273998926325056573103513368848191153205574315066282590348869245373483269425977536079219427753481442457565810522725222610613210619861029138294535957843764407514838659852708115249647801526534272925854853307789596147803512435151421986781937146522165785930636904844265686822374774889904928541068172168276735579979928601027565168178326647759922821271524634043642498762223624162144517998893851996934921596928651147040362922842645080510362265335439124277785843622657642210688832302572221968171508796240067193234417898423524162301078286388159247425849411453660707992455861091037149451574334446859246084654762994561658402019448704652956017506377252240591621242200685590041307938865150124804370944952968582491966641448716435775595354097577281890536200827161342636710568967593853573905146162504837387013749818797783032711962339391356200720686590908620361870193952990846063753723947760138928210453529929839361058305989047242998502186385750578553280354806884768114954977480039142494542032632810306435280417471097260365442614934840841786308350537730900215199691155734020312520248201368474876394012811494110793233397514876946220942062323651030758034004965181310539665530196884920360277309651289551256285474851092285481714148141444770033506385813508937485646837899452007979517415508640872027672958932505676497164663078009421157223487505949716543561457152237435440571071755261441702101655533369168428043427476856358800986479767646174282755455072634824401584951344326669780234221684649648499668877741134449460)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [25962752094399687139712835882324993,41378641290188386404914592797889539,334986226650931676194563843172215821323,153389468671470865960984349350658561347648679202681259093696350307033006987824867675714933827792114706,676059213352927876170540207665453662532213847607368768263826343921422016574532555324303618010975485870428524852122643,348927703855761219698350316338267919381,26286993318060046824709804441834518,204715715834672574343773432228915319831,38332820853848377894558275078997615923121394370180754143168394674535296141289413005327670421772970796036137260057,34238985495089327314007143192040474,36997412994932088985341109347816476,43486476661956663344217073532376094,34238985495089327422093531833013279,151202217946687854036611847123540939982295509771788046657270579700623053988625491752491420650769060897,34401264526974473646414915732411428,34401264547527393225536329593558053,303082807254484882779267842521732224039,4753999269073712500858944394281,36348613619248819020208301852234796,11240909647793338245559957897831933917141210157,2931567749430452586125570872369,5538277075787185161589065381195396403463940308284960564868973350491100713135961030926410576756988784618108327649882510389,45191318289781158529746954191279161,2700651025271695116664775025046064295482430,4199393671353677495840956224576,2931567750906282192812317611127,22068687851214777970012093631698040,230707273547681503768927867557962338121722941417491281478861122035581091681427,329669314529127008725411999445253887127,3049094187148236516265884678856758157972632,30830520495764334128664042811561113,38944762012252443247225932884710557,314022468434725911712221360924665972182640577590586518450658458029993234560179611894267678246565154959097017357407390,289791500574969112473386972039515608223,269408099157023010857464874322448136472502234062623908,362234832558000212017263669949102101670,25962128096455789640779783964759208,285803329829580036330057194135986017450,303083537579696609788990885333387449515,4437085413632196007489959269550,308697191981920974357855555794003999960027455857006410089462840340001980701678153806964495462900348892900184489097191358975808693,200727545634048443732645679314963469497,993845963730354090201080174089524756296421469681980603,206045106109543777319787973784808133823,9345982295345162611987328828936734818672896079444345770967761046575512887298481587818652655260866,24015403000916416018380011912565955,3169205089899388377286107468997,35374939035030409237454178627523783,2700651025758472939898859693068292361458889,22068687852419423748623281525494987,34401432955731096933360196986868940,24014917728420868575359661779752141,2700646372324623240917706738804126041773264,1644360053833817841928238240636792017687766,9345982295345162611987328828936734818672896079444345770967761711189510779756418039726580841944281,24016086405474498940258565040116955,4437078158896686718790319641822,30830530399283615249872344632399071,2700651024622568841397317967286723029669088,34401432907372293315395946845312231,24014917718748576448615305640973547,24014927625896258540359344638301423,329669314667782341886993695853505942769,25963197680277837977869680838186227,329669314667782341887047811617607128308,9345982295345162611987328828936734818672896079444345770967761711189510778547492220107553620727031,24989711416483701102559725712348409,24015403004542750683297541253534972,76562286963467572117400197766649731634568364682808080555767903944711018093361735918903925783570519299,180789044280397931634582743388680099077,24014897915335315691232747059418377,24014917721167018437698118224188682,30830520495764333570149508827223310,281815159004973679185611375051235824911,571203542558091852273659998187327096719112380715743787157251445035603420871515263004404792770046944449808,4199393661761154389335370634514,251163716889986576444019811048228970241153964522860270257498543153262692675653265424225559,41468604950067456087327,25962128092829455029901055595910433,24015403004542750683273349849847075,2693930422095688636439908980007,196739779833645886687998519554443842860,76562286963467572117400197766649731634568364682808080555767903943381790097564730492656067252727158062,9345982295345162611987328828936734818672896079444345770967761047224599531561195688313274943771951,2931567749135250637747737105712,204715715834672573900997489475398571313,40891804028902583452531050313159991,22068687851210498055109441380160824,334986226591490000208712833665045632313,303082807254490927555939795688977863994,41378651200962697913131583367779643,2700651025271695116663889076865795320354108,285803330275256584802972368088396666173,22124778550444591446594294754788921208657581375,2901971893439053865579837921443282954589505,329669314529122176121204561909292471618,2700651024622628290324645054591385770300740,334986226591490001536878406972133348677,40891873363221060489669272447751495,285803329681024809187524107456795088204,81320617685381837971404919882460017192468240643602499580054306671078415453702494973741822231229687244736941888846,303082807343626238195071916825347626320,40242836246230291289558373325346130,2341300881777161219535163002560616954565971,329668097535028352350492895297073059156,329669314529127012267511116365095769430,2896650335486922270927977336381814061733207,2700651025758472944737219338763801766401369,2700651024622628283070057119235482987173210,2700650360657697179471860376453654129317212,5051103672675887553964964517215,329669233399483760924209034749625668961,29208918073457376189238369511019875,354244615838900884223001227105633670500,1287211000938231860638403124289886978999019771121833318,41378651200962255371417799433360743,34401264547527393171484336630306152,334986226591506929155026502343768937835,25962128094038380849515685307487596,25962128094038233131441306458690926,204715716399240931513455381269547980146,133425567091,42269383506330724808859309045880180,42269383506330724898931301593290101,200727545010051708318298544116743771510,26936109651121710621469832621757818,303084186587093367470663023254363706748,147921341859513336150053093782864507934266358251752713806397434324547967122499489101097808699186058621,359054658098656165780100483,359086538053597608091555207,21905774902143333542426947486848393,36835133924361464179372770690438538,24016086405474351366305971874010511,3169281252668745956693143197072,2931508511770089520916028691857,9345982295345162611987328828936734818672896079444345770967761711189510779756418039722182795433363,9345982295345162611987328828936734818672896079444345770967754400029727301020952474340647329961365,9345982295345162611987328828936734818672896079444345770967761711189510776129640580882693317825942,9345982295345162611987328828936734818672896079444345770967761047224599531561195688313268501321111,5199430377267353556949168985496,5229169955971864506967905408409,5397655544949697129464526443930,5556111869978225804651614344603,5120204632899912386988392813980,5397713584015876623325587445149,5159816296010221388152397010334,40891863459698680045194426265114016,5051103673118555368540612793762,2931508511032147689380639905187,40242766921589124632237455900677540,40242826342711010330503845198173606,11683579128112548269898104159212967,19472222525010833725941464854566312,571203542558091851776215263465002909188538669113332217773550561557125480041538901730335907233168130938281,69726994941173321750026259183278186996086839702697837238821010064754355678361661808524797318432658858,181245115454917082018488752111769658049402578048428,4679299420636288975840981683160660353684658445192109236136189811584317426692592205262843999881263551587915181,19983776343622017019636671540078572498660529582,13471261792859105785240637401434445707944924591,81323718504470182563112760007831323090328931021377230417348215058279468040469084019456293294118925256097456559536,82523071487762040250324135875967592993187860754079520780685873307056342568777277836105578026746940824099928249777,904032306555553959089378686600246694100966922827077043,25802961178857866830027978507090895306318359001835526907948622163426638800847370294710,43829788191502278694327,330041766593454182076880312,26773830569670458164952863059580346,43162017529416284924488251405866427,41945072953197184699051416328705468,1039013191181001509110741841291799496815519460293244866696522628351689074266237663334396695997,4199335635830786269336103491006,82526172306850385175792176062802055824761004023691442845995217614653676705693896208440272652336291921395032626623,105262583033126436868710354741890553928132723007791325388051904,656327998529549392757417173262578714747256535070292923463530142214946512126612141380446267749190406155594846586377665,676029001627746632363556831848506018596655288768199510469387351646403414743744613124421824779040550656799419016517058,76562286963467572117400197766649731634568364682808080555767898498863919362550522823439929512877462981,137186809286,42269383506331905562609613042521543,43242939167307185580800907216590281,37484250253795317373506799905510859,108524213413721982187621044777635611778373124199891,665273915421749022365218938874058154278452016934552838006150483831462439348582734306786702017439939532253,612000741558605603643603391685772646163400712453693159633971374864504116865061645880873642114852562740488648532268510,22123733193708003007256512915451443979694282208,388070205934956382462776803,25962128096456084878763556424652260,43242770778445114142980012639426021,329669314529127011234061102679575762407,303084186547469613035870263197219165673,86176732650,37159692092101738279995128829875691,4714380351523042100796253967852,69726994941172327103553455894912952192195927075953261379341077696214315831384200096911339347096212974,36673023200336669751432079271695855,32291636424575941931260861657224688,329668746621658110020739245842059761137,2700651025758552178941706838402279394416114,520872246318556035876081059660764140187873598341944830,300424026853310995510707586601815807487]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 132782804344219430327311466433878718327548959129811357925388825316618240572491530381227684437044216142139458668397004088091512750442453386084434291289304534769674051961747981772013241887573374730245381910179133512237307196159235202863678327805879930511320387165097362848268597229653880733167800749715721069884357596227657794125785300053773104846270429478954342766518651495746648913575617917319969994275571805047084866503241111308253730048982962692190274169251692773295405603930382890980802292483966317455314949288920055406173804133820818531710255992461671010508643796585217302822410335620223404866553185760807151554710992102196179925386188787269912886165092158933498800584857012639608815884679852489878785280386467159149637745069978603764467651654662388374426706437271972989857177108193361089614787912013766816737571247246777515408596541447847941904213942500478649304829789300847610306679543804231667127877076402295584437332551911013768119439182636985500948303587442283528807346679898258322456212716230373241747727325951671986863228220673336427612029126444686120177980355883849295494982065109683042537089053100318237551618637442188487870791703283499279542496132144602114707497442184315818451814737107042373622498450437991556245892346186258580223943083870377177637199459355295039334416442889535407406158230368008155268133915254793776402992795763540963214938982550409527614337204387531650302419851354977876970650427423048616729331310705022677048654464820966394042112657089616171309490980783146419055487718422091115249833941870091039415856093073520182096471394357666938152969118495778144715328382230373013280383530324030413136116443090767579491124560278007977742402391515802440551687010123029652469225185050580804726731888329404890071776005948928742184543793519788279060875718693348503813083480565545230587261864511221625222415937827712210086231099324247945164973796985040274717043792197290989963610282541058287762121228177662515504936614633153473871981163283421283813375207810089789833070951697959037693878833863086473520731939573205824536805196744561202905562099103449516186420887903104411991756268178544210113478074408322560750671243755226632032862118250685380246637342172878394575367977452402316277283735400634507100295600584830681959101225159819735683427783493170409403817043483320081925721711640160118301351718622357673338673910311665357842618108047719568314584870931938922601786585479010443323059357870668086473955021858099274608539358907762173412014574339971990344306023379764627563677795124164266998830534081135829871267188669149721701430272236912815556373934973174322855234328396457694693728681619874290980320696774905117044636523899130604971973434743751734694356095608634853494696859849090617790305559239836296408411797837647642090983413041100589462771997555562557652859221593687886246731723776622570824252695075350344779515380661967438405054947613462783093092416103867611623521439861884538787526814192569894345028426993412176107804436335348055612658526769921807871787966404666040717932080388864970154867216780867619379388898919794255120453762122839814285218834741666771702781146493216929389501865626760859048557469467422933801829645065661121960559611295438181520820591681536605713646507902521784324700024863862330292503216729784584736904001505786283089596078259881099226519876769244872880896908712120270391805997582476252212376228198180946962050513268806551349637913431903618749876241861883822594987788263951797046540753928962071023533381408018759738939552013630046377919020696105214386304209239664754447956106739625494273385566481359760370133434945905063640343195923163194421321316422820100692435055688289913882121010451467567067644866223466228545918993759549432262422426858704749918745614028091632661025703715978388806223635547292688188866050756754984015360066927738346723634438215113543115576888176481048652224929444427364111365966404669789751340267838112373)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1365044001117487929582151035854289045704156441517233665,303082807343622610384487175481714808322,34401264526974473574346326309705220,1481004571746467187767210688394810408146437,36997413005813602061590875504645638,3288119873500074831258585699849,36997412991305459100454209546622475,9809162813379557668365207738423880430771185112591521814028,24015403004543193477223899436586510,2700650360008570969491268022784478535915024,2341268975356205881830385299460412090521107,147921341859513336150053098307318250391856452373856753751582677537538646728687295683956011716831188501,627198254804726350785742420104394601550384043481563795912850178417001218591941239292545351905565709800982,329668097535028352202810854116779628056,2700650360008570948939381839642366060172825,1595404420867097256681728889255074673556724579534214685,36835133924361464179372773106357790,21905774902142890748511584419681823,329669314667782341887047864394165261856,265863855068840694855697824928510776865,9171381261204932511828412091348095080017296630266249025059,334986226591489999765774803113902609956,329669314667782341738987399898625218085,334986145461851585159093107324897465896,329668746621656901094343174866144335402,29207858395574822084110632958039598,2204199759058853032440738125538261662187469528544604679650150500277017233624839202058566473264,9926833213547587594103906494865641319206241018732219863304251479687007139228509021298446366847648672224745010,196739779833645886687998519554444138035,1486468370563103889895195782924636499580469,81927092120364850576395484405024813095048301713317677467964559607132167280841413869991442881027611126368340907575,19472896056278242406129368826418746,40288013329350044784188,2941563158437869562961677030982,904032306555553959092056440055037982859298305011357258,1256566527356689336439121618483987507795602325998839320241092538862613035348760870235332642973386652358227,8511596062155553586717575091006668731321987203292815848052622951552322428482985779520968308397655,18824324472458768444223765541557853,10293792992105999044109284298620825662867722772417127739427376681865886170615316418871089380376030560158586465,112498021908509621698800235128068180631269600057280823090222691,17201286002218911280770969779344996,5051103673118429267748898936422,829419474954409802416448413734490844494884033455875334750361884268,44542449573744375997458735486309997,76562286963467572117400197766649731634568364682808080555767898498863919362549313897998670029228447342,9345982295345162611987328828936734818672896079444345770967759717347517102382608684015990421427825,2824675684793821026167745395510752537864490920786017584463445241357411247824409436775181974776995155663757667906860717685,2297891166231496493352251135606,281815159173344405156019659441247262327,9927211731502707832408738849116760710537556817692754383786423461114343500241071720737196817875075605180028539,289791500822561956476607513468725761660,2341312181026748590427299748861601165776512,37484250264677715803402317576214145,47371563053654512604805,616653585807895636866553899148732839737697616410023570,285800165773683075890510620397005117076,904041075565377921905630841241999991822377204750489237,951961242420507963803309468340250017608489102569925930695556619853141044478386154935383304106598694229656,122688935577,4679299420636222197725118080550144025732661980024686893788295303445305076838716242126802277268461203818124962,388068877769407265973048996,3049090863185692273556871445893619108615845,2700651025758472939902402098495965078394536,69726994941178294982390375142213670649502043953073287603929016206508094370965582124263793320437847724,36750111991715876574893,4199393665450719392253900002991,338973910638288843731310175021873174194,1399406599919780902522646784234539331884725,47375869029320257705654,26504215880093624324621735051709884698653266616533593496583539117323818683,38944762048520955777485350545692348,281815158925743098524559968990955738813,19473212983437327904354151263147710,27259962848027163633217574937208534486300164131124631548887481470730817014751276668612,290170532924128617082427077,522114914923080699307790453257129411078922636304271467747270653618534921397839628740880030033199985930043122138584777,5457581767096969268162317907070300790421427772899120863946270805136685173579482351551081838075053797907245315925607552717,552514816676287322310940375,36997581370494353021875997641021144,329669233399488596626911032522881636058,13247584645229734153762334567582472138498610907,40891804018024022179603245971543772,4753999269073784573876213421789,34888131550802225155689387042215646,25962128094038233131441308874839775,34401264547526065005911029542262496,10073617124970952178996634907212117829818550237884149947579627737367322143102423707814663642168897351519934178,1481069051069654847481852208435033685628643,10073617124970952178994645492671825316551252533456972751548568153284741574510821877296367599277458494249342692,4549891071638355204385110300131858758770988773,12848960464113831284714535611809212740503681601742701696742,63583037880682445071679369822354803458437265528551,82523071487762040250324135876878322806939117137983636267079133644786745189818689156946712040159736962241204950760,4679299420635821700155882120604101285332586675943854403656342641407057736516127816503653382191703484027475689,904041079178468957027499746278451503659484231619581675,37682762693105587690167914525635253901370539045044727794123862129578885158398411453994870224528247036792441755354507746842348,1617136797513395282441248437478981676144367,5397709956205057776161970886384,5457581792498879239883947341239208086608672538791011923055676031398784928851391704113878794054115584235549152411906053873,28337225423931683935987,204715715834671364975213941032007898869,41378651200960041708103350944765687,37484418636612759533123763828102905,350926333013140101358080030046031255290,2444758020084025244966810281832833686607613,2700650360008570969486398046258649544169215,194748884720298308927348689736665649560902680286977,388070943804739122054141698,63734730825571374427208291101531391032855868995731255713831507799650685770525166198889637101317580618241706923779,303082726124854930800897401726894872331,4179560028158991884237173528332,168818248015352335196822851897569511849008078133005,82523071487762040250324135876878322801510810977051186708885000693912140401017921683108512044538051160259470399246,36541956938209240966662420811063165305217582470927,1069699889406013868998261839634,1486409877147907927196495103754901710280468,22068044119972070678404813124015894,116206206350159663550208675334392815437562290816877145154485293322935727014882813881068248819669505816,219341036752613524056229324944207615769,2024940593141418256849115066732728338415293112478359588168990596756865758350655442175718954779,169496529740660502482443517802074085149,24015393153007870083274670648596255,285804709479109633116561196507926566688,290172598959535249886320417,2466266728938290778435472234276,2078027375915739230887082817089003412489699560479644737932604086557494920685675106863570753326,40891863459698680045194425459808048,37682762693105587690167914525635253901370539045044727131515772917684035604969848152769896013983334206885648697223466566391604,12359480922734650916219763187128347182850564254736390035254,110356576607101796621070923332704526101786609882938,87771946927980509079741772316705431476323628259533773566688918713084354067933251684829699426937313100,14318020388172696730525442357800960131483146065,3288099321908715335158465959771,69726994941178792305626755980281376994958089778172355419120688209837875677534334863222365288025659228,180786690877151461277913056608268851166,1039013191181001509108864458444037879604124342488432795659963276571848987683316134840637691882,40242806535669791162333526314457067,36429733326342539663833956932294638,107065778460608850265677198616495065101089477778196250826479600,27098388731364184778277170989963249,159522126356183095649660435885751572470,1012252234188518490466347770936433361707531857238281390922858774410695645344030791637620894895965981952732784941825348114180654746685642566113279]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8026186988467626498445889823399333587869522230349382145547099208465580525027616186986973615390348876720771030871355298548330330943243657147161855651811418471245459122457472243619856091319630896896517788543186407241457691084988057630788327887696224659626310974589216080456874503303595514334321503966452591646804488810178035787555330536598785347864628721109628698398849129512781694925072730021099429032062828299986062534103792987104630881613647753044238276030207890291759409639121911956530990605301413402938707443946182998994126081676753539869061418820444178371853134489217707133314435043505601504903202444699210348345828557278077430616591092861955390759154382404348657902543346054813503052485497262178586168933001612354797382302239486179175410163560812596211667702456719409979297131139775777121266853058861936074237188698968501726726229672550972106491914040783945617228918646265133771385188251955530157750197749608802836910107755030012236579802961126680840915385213994571120983121540213773974784213584057407487593807266158239564725058936537380254284397971719936699765222719420412435646418222362505832269182983489660352493295653171022967891063133965419490873601749032606515053049186372280823489900382252559128263353718619908915648406035491089133881155730619524570261773702616854425341079473518014171068712305626122883192581788718928404894596858030765077793981260127895254153839487132574335880473817496579694590166414190751717605979529941438209259203435463722053378802692985020712700901691589899760858272891427929335266939827200959016138505535048766731399283030486387313248931058316869406636945094764209279865350022697961697442619684993480915905341047725233189994248007746632427668015675000400310498415511892742655278739096837328247494538845021725911210722946961574811251265020341106972913221218573009510061369756912411268344898036763956945814763171830198390414444669803149031172993999553207724449207776983199824686345824426928861445403542850718664289840918442364093677738957029914814476918290369995699503486175208098440315509066587905044392583500050574746853687460087071539740713714884763785426131529650992538676905636414508299198196159720612653722983117558139100554764494237402320108605372057997286290423190943091425389581321026606488180355625326183793116486111974133339891029015911702665761016072193547485513642432696298574864536047463972127240763585667366454771276634859966345241480624514080463755368569079142349726921749322618651586073117546474182821220332494198366003378936857727966934277521485583454138319328905166457176462499852519909294817393770811424230441396192945133194212213350039293169451932993884160778891243431456285246601048665648033633875127240662188505771175910480566577364182819071896525513969760796311811747393264329440577111657742860259271497351116172198938379077690266989132011184158787058295467787058109052397604687351177017999883676059869587690809794895820136796781888627137815179217727855905820293199633246676218213682979728804043609511996519887184180160948463703111295563629570158116761012651884718214424291487628385591317578659108171710050152763574675202815016634405475470666252759556305307542498639848306725529416541640331200556335093632104399396856273698093333738276683015879720120525453845485284612780797580943604823314146155451597367180804213196384713460641604884418456431327619868099588741361400021159458505505977971611343126818525275978572915214650639307623140983559171621788218058084382858877106875574014306119445123793277156178887970296616639801394840925797142577318571634705977970553)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4679299420636222197725116137592198557257485165180917163309395774088406932609932660842024557258551378277668952,290169057184637907911874649,37484418624523058615119703857109082,4679299420636222197725116137592198557257485165180917163309395774088450492076536635988707043873563101911685215,2177964680067388825655868675977414116382817,30830530399282434243902862874024053,126832664939098858635389399105541142766585348496771184029426844198827434643977032398117098,106868932620058592285278143606612802948402671092047824969373931,36348306535165232581810368575215855,22068687851214777970012095779477747,38332820853848377894558271597249264182451242381663393365558893802489408515645595970877121944032056552609972066548,40891873363221060489675868712212726,26936109645076196025618161952397559,334986226650931677818183599426451020024,26936753373896624423361109497649402,38332820853851932243764151399155290581053318648411600167461750883623576634210060537096658988850345527442434791679,329669233478722805394613746869342836992,25151990491888110851714699422800130,4536115777825301100790985169156,2177956700724081650559300210336273569159430,334986226591490001536878400371842357511,1287211732447286754534100815122849225521768033678694665,10544838503803155858063781335659924559574975337914244176139,53011559360856856585287904925659868458708321626127177141537484621258037521,2528847396715896621939552713064481041145671779269462777494519145929871184914506476079496829258009837368894628914977324139657117669652,40242836246230291163457577316522262,2700651025758472938690081951870983779817751,1119553376611930238258924976790311678721527968246208792,2700650360008570947729570576312198826989850,37684467386427220017347901156975223622686738961549767137533662596194096112072050656607158094105701002464250353995650034669852,112498021908509621475820009055347863115289884623480265897679135,289791501060241607873256039778228803873,676054403537718355360089490009190527240171649234855261949281199158807921995223531803336967711909412948299905736218919,2700650360008570969490235005116350801025322,285804709508816567281951479211538979115,285804709479109633116561196501484116271,334986145461851585454241032296264898864,2700651024622568861949056900735418999675185,1484759985806680731905747628988131621336072204945103154,354245508532341465924518042068999903539,2989209807806712457513357347456443642616116,18423927198009030462166175055738501269647146119652176896242434984442231860420961111840920455715125,41945241321511058780127383565474102,362234426592839871549864998254004541751,42269215107799165185404467014703416,9913353851761654352623507684466718641515608946099530014435708078666406801581046697569018632575407,4150444464392494667582623383307368984168193120791489028884398605566097033665092024,13732049106845492340141890923353330707832537940715158018495,1210126202607623822341736777889005347651687220543873901832202180806849860842230496628213651939,7549273833083974284176166074902309251786691528023677622115007177595373,13731926384918024299751670402807615764197448938243934132718,3268310416200443119517873314288,74707121772290723267907944449852679366081589231312632250922966101141702899345763142916878352373226574660350614010,24214462158454753368118147533873979995426733900637602745946233626584142502365448193287179122563014444499859299859008247019696351566993919]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 51080506939901165226371246238749951372651318397421065081547269009481823449151404268743960416283854873086753645495179880471020575994538891874384596240659620819315279457768115888120381922151122634095251199684875083510246790601801646542898609602193529900570400516805870029793153177292522380656148053898721293280947864186423148874671531862446129738038798831285486878607109386099732583363461617208593589907440159098601670077100735355632194606414519411018751668022087798293587327104561741911176491475223866183130804372614858960504522205581507864480710362239006572836611041022264239799770082508069582763544367883928870485513406276049899578871504599852398143426019160800207326506851532658866816231365095604664742568800378882629990009804953499238033231933270247277387736437393842490427338664515748903370230709824222331120730968823093308828166760566592635953732944468930857898169588296120756032420385007521092233737554451233401310979709809630676439983597258274472660502213078869690664138113125682857442547492218564755728295763520070173208824894218125001899022170113549188276475548027006849528532526949650132415703924869248130814249904931873380331895360136229472159281060571573839208311433791114860980154320412064719847973426224607355392353587029257824566699658887527341372465443335491899518533735180287822351935055406314800422379585570593922359551221015299993165811067798505303651124356059998713852079028351094216350667284822050757436343731536682655747047264749054594353361367204794985578967423946478059264702186810562118368780462817257810037163577268153054381416018973998501317792851135909675438033093267075210965953689445477973562344799132590652523811886833258260574602988529092968651057837020018585144087700640552519665072834924767873849620773965573461239375951620728325511012505589101542490470384126593486608055599516396632354306251664560726902416680099835538142195119330197007493241631603517128144635946537872237527940492802522567924715975104144733050991243252272947352753943347452304560079255049813316340586610026519065667345974354072172466230853384259362656631003570870829081820976520265595558785160886752820875708898616572417206764302172123821479288873779824448578581121164616336061736404139553806205850711699638833114008518802704776524252348250664858413369512186276195968282106821795917002138633350194843953379894290928002006589000953511711599718056086244784986192274523118956035582260363384775557781325641397364104729390141271823426935944846712142204093449006867403681283779469135039002203023013248583309058978246013794980958592301807620317344757915161461015002213123041555865491652612793500555215326785247063918515132993183575617209063781267102211699790965965713091321516997256291886695823409874488713598116765312926812525548494824888377732929189385846363264788556076366782661048797941530915129671131176797224138101939834683379891855137772354908619280550278929868556200749462770910771087470109663573434322466845840755892810880991103030049855256988931016272818714478972715009051388)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1113234347057122324119809062082217427527979750005964184712221750040140085279661814593331433744323324254747,80118163883001634858083151033029628265045963753697866633731730762975829125371799486525095183419300196160070851145,9913353851761654352623507684466718641515608946099530014435708078666505827112044614882686608186179,121319355060043456867103957465123348651404796468036,5516518345920857878089835912008,80356661767205336419247791762621884832238187176470805066390346,43242859928264339102089824987945803,204715715834672573900997509266607872844,1229701073650368143068492503827836874820777828116480497294869018795486070950077797214477176702334585117524,42270017320750506637071800070216533,303083537579707492335030861186820479830,303084186705946492017031807291598576471,2482865657495113662605295542835860522408793,84776730046938696971980846140639459486599932549990,60190103759807800357692851183305739064068024881655518824677804559957793651,43833517618424455633865,212700576492065679977564842775305558988,5449923915134967991215874093698619248483766735642886156760690415864181665716240926240445322505097338664623083,44645776712785658251295769736719972788089705918693224616215591324172487288210037792900141210940408381418667875327]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 809305493793251797708905310420600120263089116798894105554755112987026072206036991238633793808273361922787762074201797942420156755544521093944849245040270071105034465411270334916392946860832590742860224855687228650903252881755454810532202682959965355469627069035825344128597118108169727542511568399535000977717262869617473187567510030114321299983170382045794330060653730116220407935639134735781794977504827171425961713568553475621217230184578094476374500159432880529305931207020884995735212385188822794052785364382327653855102668676401200895995105246924176256741076316039366682657918680940409620606636590008958861520005198498849505608418639319070910672976371948256721172819139247048641562631361007448762299346536654060180852982362716193053077510661964601318948061880734953761400353891167893507142238973888708667215723540182217143846975234091044699126316518629968963241390173824087576056258598542720170604101474678741735896438127662271262687878493550204933721637836480495302124956387745066419837924825166986021907763746566080329375032428187612924540443349368180869880135888454717663760046034412414770746735712830544784999058960718165574116011721364819722034914839802240512227178147620443944063700499688775892976831602030613715400835367575210236188678892285024702453412484802209776023242690455980458569902730187357038671970184692502318802807489136913525201541856121763180476347394845621615756725302426162809393081739332175325166661621285154884135801310184138546655103048861331441951149584512608402460086104458153830019940355235307812920574918808421036544067711342346923252375475031924310257745707952050682337027530453248843508536363391419535426273705033324008370083635709559462367345038896519617728944416075950193353932430390366290826564895803358647500590756191338415233295025735842971169500562501432672308672923003899039206015476131922960340706569455246264440627142306979727488164695953662557114627282714219468809833322517731159969678179758566589827221842794325777024391374072717189596996374417719302895837478094066112468519771862507492511058229036138042125454127667630780914095590604737424102796377365837365191938471896746350726763455060350636500955034878388084096741104444753338073251715552283906821826144280697009551779463830983829149336970359881096926315783637893289268129124671607195973333503105537319929574273938623363457205267771592663850854367183031803804165796300445329571611341424000487022331767755402565654831514594634033703783084660815602649050543421806109513688610075658164050990131838249642341505393187454811417554121047369887837064617549395508983278208596594424198395537854663309122167997681207708103009034115074407823358764900241055710600331236250601907290374345760545010887318409967338344887112909207086692556653492111373181483349916642991995911564249240839733960286413860044034691661)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [281815159173333524528423103432632999073,2674044787859239593324167928994,353595011656118440685056017081438379171,204715716399240931513455381263373737125,2700646372324643035865387904038264422964390,38332820853848377894411594561647306397127846602832338637578767468578276487945181231149162500660405482886556392615,38332820853848377894411594561647306397127846602832338637578752494763028119609744381892874286829850283589532490920,4679299420635788317188915351763587206680645337259806962595064388254184141594870726040115911557304889886481578,38332820853848377894411594561647306397127846602832338637578752494763028119614396842177016029632968012562820078763,4679299420635788317188915351763587206680645337259806962595062560395877455342840544854274377077361176966438060,4679299420635788317188915351763587206680645337259806962595062560395877461988980503966976967029995794254109869,4679299420635788317188915351763587206680645337259806962595064388254184141595600972018846031957220870204791982,38332820853848377894411594561647306397127846602832338637578767468578276487944516617151270042723953579356416220335,38332820853848377894411594561647306397127846602832338637578752494763028114163232344615914859057084112977180859568,38332820853848377894411594561647306397127846602832338637578752494763028114168549743446215697017868884492557589681,4679299420635788317188915351763587206680645337259806962595064388254184141594789596401699681526101817153395890,38332820853848377894411594561647306397127846602832338637578767468578276487945180987720627129625928551475204693171,38332820853848377894411594561647306397127846602832338637578752494763028114164561897159963994299563829788644842676,38332820853848377894411594561647306397127846602832338637578752494763028103276190769687828039259667524760551660725,4679299420635788317188915351763587206680645337259806962595062560395877455342840525042395979035350220534815926,38332820853848377894411594561647306397127846602832338637578752494763028119609744381892874285501648681484620504247,38332820853848377894411594561647306397127846602832338637578752494763028114165226511157856452236015733318516579512,38332820853848377894411594561647306397127846602832338637578767468578276487944516536021631626789070281463304395961,4679299420635788317188915351763587206680645337259806962595064388254184141594627337124870468162710241827462330,38332820853848377894411594561647306397127846602832338637578767468578276487945180987720616248998278011641468656827,38332820853848377894411594561647306397127846602832338637578767468578276487944516536021631626789070281465720315068,24957435293893302142006753274595967977174177324881372793064958943294064927845964405881353932090322527600789033572965099347133,38332820853848377894411594561647306397127846602832338637578767468578276487945181231149162499332203880781644405950,204451309927573929042768196012687287676985883947423768144644821275342394163865405998152281606986416803212411630765244515505773759,38332820853848377894411594561647306397127846602832338637578764475422923234256004750002625097712781227536708377793,38332820853848377894411594561647306397127846602832338637578767468578276487943187389155485125522848170192029195458,200727545010089185166370624409654500547,22123733203013410254319563146368901555558980804,26286993318060046824709813300206799,360820133009094493633250050635717273659543004652695704144020743814779881758305712312061087314266685998382617645706291215828360402,2482854357758986126367738331466452502584531,319035490404374433523173837592878128341,329669233399480131637884917059992165808,2700651025758472938690081447459029421301170,8511596062154764362619817532983847207434920322678540458174693143051480968058764058870843883757006,112497825749082582939114511650876170894565322913915353217637840,5084119701865993295570995152852960533448437196552661136795417954846297312751224744880673081917691818432337725554054766036,1595382863628683746732840535666752228087485845148376533,126832664939098858635389381003182912676423645299050563731000690632455815552071202609667542,21696115886713367581569410883856090192613504910596813965336027,4679299420636222197725116137592198557257485186573681661067108262161081133435353993705310744013822847694773729,216635893544315793172674120127243574630222222411647320746821636608548802853142670848330977367405335699680672771415128563605675519]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 996618200557677432075443962044811355610492996998127054432399013694763873747355380478892636101241450432866592408810249828672873846994925128875024071785086257308994202447162136197690937706150975337711834191640399361463232640623318846263815801007185505994724479866804402795614582390379567985218978751819797369317073875729906124652160289686473554261538634753768892103703252944866986894956464130834918628626411546586691625423244172703655023291274323999974363152925246755811102451961007139836781099097828456364641208008494979693659758879215825443498434462457913491587228102305585597729896279713802950250543971565290339179108871359436735593006639632114594944669786154271686159859808991748381411829579214578965946716543510261726651395800368262698919301325863030936681723623280936959745734684066222752511781733767313047797122150809401872890978772655384093701216979753680031515864357218428925516704198664612476797328932092948116241315922661484955919984466009225638124621138127565300614780889165051400117913911646950930931759637134384130459850949668598938916481948401495047694191704755442967992737378122956598989792394929584733247385792270739551815801645874239677341523877500299781338912553991382423459650225829929448124763431549679821402088996952230177578521527885957366618113469663426620430076139576766800464380120097157588688551578389972730602744724251710581753704565570093735064715498917049012554583058612889314355108606100863765456520206411733790232207439651456684348091528254578729773122002696155938570205197774153227247338789326680104437342038686452967610646400602225430185681332983809598418991415648490382524468279317259212814183663853350228409370329710888136668715172901551017828790810529228379782752336119197243605274929433578569852059620673535181741658292318811924971694879687883497013195545451590181086528099566975114120891095491403747710054710401853279098012852444112710623254521118822725676620496246268243807917611000324912315296714402436354049144111934554056142442810649420688354000603075970498626584197384982794012201809695789717345385329537620776454076994621555460040393735846665928593906564881795513221493574633722103269922878295375254838387668310019474437820023834557949815192284114008846417680412647619815116051235203106901829916648755320392063091866570871952561662963619723026906963808021036225817602774777571808609010828316669858357009485488378976447797905957621124740853447009076278663166745002713985206456744757893486592834223643652226024394618827507080064827468535038931541673242408342921386033165319152413957162292049499633389497113155133598548386508046022578589516495093996782327716047422630797993697461148285530943127907318823653519370954180552040370688891045599247616726719253462356152231156687831809185393571694893884854883533021170994463109144594305016668397678046084453137360191078640004075026551371266052332244074742719039772332575122953077571029294941762966266400717902124709940467520832500169699305220460911559112326428782117113000136241491610328)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4679299420636222197725116137592198557257485186573681661067108262161081132105720181368476494889819456107814405,25962128096456822784548699386715813,4991224191936953688893709368195867011689765946286965195540319457676322954079460897697815116065022522001825454,4991224191936953688893709368195867011689765946286965195540319457676322954079460897697815116155114308442889903,4991224191936953688893709368195867011689765946286965195540319457676322954079460897697815116065037917848968880,7339766774710786957524906748675776365613780305241518187882654089737981049396382044342052413167621072801078961,3763492480380742175149576855218,329669233478722801114410671000509652660,5159836853800137316764074811061,334955385490206921682266252445782364649574913081203252280248705001754113189998276974062963648683812256759728501268150,492563410275784838531382518776704409150302296359794490345877877432028979552823714591376913350691216542003115856076471,334955385490206921682266252445782364649574913081203252280248705001754113056166567242546082636348094746250291120807608,334955385490206921682266252445782364649574913081203252280248705001754113145396786577001717365612375711463005489307321,60127369418430766422287892193341005630422936006558292958584020429149359207639440018272685144762975292432131923642,4575734696852143495494330949307,334955385490206921682266252445782364649574913081203252280248705001754113189998276974062963642638888010785802395164348,2700650360008501615829978394264931558399677,8511596062154764362629769409665922559453364536838175950586817466510640425038335446042000712900287,3479275619725248328994404160306048305324990144,4460688102808745235149595802857950492928089793,4679299420635788317206820263336091819146880173542894697944200903624195371457253862993381253397021674908524226,157130338433506683903088477199329891199830707314372,13731926387110321368124134350590634615138937980970755169992,620619930414066899799445532807018868818284899473453121733945930780211249297746335797253210895820889119607099633016522,9780049302124223005137103397586624544072993622277571610562955415402322891280737242007457908132201409275862731,69726994941171829658781659292244508798769931710604988646444681478672727182983682181566905148690767564,1263271719916741504847717972698755879935694,13069553034742291292196923496931323401928383117491194404559,1676351158135453029134208657396451941024630504339283665,1619390227322228322839791647250633950893445995560378070,4679299420635788317188915351763587206680645337259806962595062560395877455342840544854274377077361179382357719,10000865737349224923874412490540398087703939399207482681484086002049775687720785442107994491070410307632471769,303083537579696609788954856536368488154,2341312181351504828573269268657537818205916,314022468434725911711019782649014734005271319370402518119045140437098726757256439550017642705353062556958738354380509,343618013054247860940617800219011161822,610779349182234354056414455564160009457224202784447369468442439868527990716299791395602535904792163857840974726274791,48414697853349166728731543521446705321473835663291220932075245,395289707478435967976068532599127273288603262403459344226493896978808474796819339126980507531813642099614882841337584,1229707635402542492104569178178457882787001511514944333408837218421421278508803870004806118739741530758900,2528945550636690764892710097158281899864375063071184374779284784286310815052357865174513497830151676817709484222010648655803470421751,4277343923991718136457514609670618048950027972822267230228250100117673419721057699918970122727960176088391225741945183992,159656241390585834287429446122819246978912557126269883688018887192617772061943242925645571,666208715418539858940847850605423424510676194801480163876466023444781414425615169240011135644265462211997451834990345,303082807254484881893734002214568206090,388068582621497687231536907,719027789234016323418597553607700816953371508868184426843750579012062800353643518568620307310133930729238,367550364822249360777928970016350707483,38483200975587119394058444484736104915345506549921260112047791591893332453933601776659864410697392159321485319967,69726994941171829658663071004866849888678714930689154739799220309187520534682961214024245879079280416,571203542558136666567694466519856991597566201157585239033212588974213186483599611060207641742226864840481,74556815046993198241716565973902954072041027347397470351344785840103444706039193390970111984330667749029175205666,571203542558079628563767936958324212058777079493155847620583455599565378989935027999624434640110892457763,147926982485468086886665484610254796905310244713195565070886692599469920596094619973420955830885392167,395289707478435967976068577418395451117623337874395316033103061918059848387958473699519275627690037684691744311058231,73347533182953235193656,38332820853848377894411594561647306397127846602832338637578752494763028119614396842177016028304640287678109163321,5538208132196658737326964521914529568305913475318374420016616516254869777706719601379519765356096864157844913926313189201,5890275649405061721445151159154285092482019400648166898287741794643322520679914392464964601746587968562372514,18324071696438528479699278195676252620034669644937946760847468419569791945476968248258324617863137,5890275649405061721445153041322292859197792280397457898061943961640439223049748701830738800069424426768244708,135620259285536971306728659723000255459728807420215788937748096799493288796680979513420001342799323118,22534218806231925115273708664403242090502028508703368002190330202217231983771964031089734221703617144183325740735169328922386733591535615]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 37959118577649300854977864524621896976969617128160450903570193966567599603622942398379739857747916775368482148679395336037101908505672782199166549181193003817597028689497118524073477488933636891389484754210464407053311352184399827203135255396000118072163529782048177327356687150332702316641894480674763799303840525325944646619676617895391739708406315837114449397103566396519780636832564358862669457615380263010866418463857959506333775313698492335489180172113717352250871163986564177081929467072619075493340171847050057873360689197448307118890744947998187741667778617284303703334674290763737249445466893984997987114948119577791276571436024430943547609309665957006858470569890340491650161173759173877078825015272172941579979912409783749220542302462783579670000430248822087835462902293360955532169661381806413955309246009184360701072719729328805550975599749510383184725768324598817402646720925641892969010036561362511298484377591483571819708081237878623106114817934778986221142267736546437027449312179780310795951715546254429789848660578920360337465326348691145785233266350274187169622321249202550247286890518555150709121590735009533345423798976553117611926191393027201829980435933445388804025420307679661088339305426334298646486831552602299779935081261034764186630994191985533042672872063997112183236654384597238587135832075267310031183547450384431695994054437207205022158873357863843498460461639441542229678199305473869292503528100158479380813666156462589391621418437527832988580514589741734222801090662517165734994598955729821464144075494797638942993218210000545230376933724598277805336340276183879407433008700133828977145878298309492549192643273600376876819112331834086786981297666002118999234953031170105807352742047402805999512073600293741597689694285491802333853118547138347352012608860814967772524843369997454594720936592967081846787151739564514697738909710511546126781263077113521945454687089083743216943673487482923841505981807198505913447683908493038005736101022286548678417688744239080521367589413591088128840544069984439840098748603734416224157241096559697412431609456921899033945860407282550453816222311665058109627822436917524251774473993719549129177412025474247185645149689312924192248934397159382929074860522464182830035011693016986039827674707162527730821314712809535777535611474367932952837177236438163887390638166066409068862671905524842001634790061095234691818024672751214385145116909845221974650049907228213258357396490800105470891132164120653168808191644326693396568037018604573313919964233302494317117484549776578097737353434265319164137693001238401156092478959023582534734112060023694893742739260451404958058294693233558496832617451301298172824450504708285202146704126975998542113105192010640500293999705661398947175529820351016533894001848871217551331114576215231030023084394055604073371280929054048063213108847286010127051264000851569404700837559746768838002905221458803843498575247127080390487434251432588816391608859334921714587418054851188138557002173933158162493677759653496559705664827179241730618839344814701638361885629558685139293567818662652)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [21073691127132418637440046334559384147339255927517451306323418483600951976655617233395936830314421918338430761764712597266447,1307903929471679154482622022638135271251251667978402903511124087874888948386043549765970534897,34401264526974473646414918148334067,334986226591489999765774822905111912948,329669314608361218967845431165408780789,2700651025271695108202441393321888502424055,4922359118844283293895594287608,314022468434725911711019782649014734005271319370402518119045140437098726757300002339610348914430946101080325743550971,2384766726542408392193880989222294114980908504225644633245402433122638943382541549402927457598583779872260136373233572923963217125884,5811522442674509982261175491289343034927835964850330247679]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 48766403072896373934588258586679113012559276566248435784503394764956542396945992674507862152486949182460402374231808395141121402006759571448999211980634496027796720606385831878368084659260479142266202569088698606987766548272598873169613526024553285502923320819845481268868315172192040568779730063345536365535759327947538255735040102181359844164877877886288774767045216073520738323571659037044000428116520862922927529572574952831022036677485874644649818548553750799641522894627725699731623543026894016203551492443485553446826090315709110755715614049266664569338558043053378030287134424394645761526023415477021262484485929582805661361038940063538235645856438832019841840324505616323425831490512869250401192133043424781557528653621743616068864939252288843058366991890314121184257409415656143139059943270635433683722893451921479684988612730761477309321222687318557907375046764481395004641535816849322209386754538768291571071848052688506875129285757687499788864831424416356574174567781617339985996139637898941661317833106921136872058714545668635236685346692009148046340278458381213725401075559349857235166769805464837819111238099194814991094375880548177638766497884333780136172385600432062777952502587829691384075824475191609633697230871037150826938284618531921313775274534996482880425931206851985754375734387227619092782916837700718891960007776814635491481259697458631718642075999717018778213057384652339211610686915383076388674438249790146429329785509664120877504826983475390668778756754909005460038821013778458656571757372640868769751184306694110913883780399970380409367146125931869189712706160612787903333624850838601887126385544146527798261680729881763863845815836277541385628955945427003417615427955749131652699862587332473580543882834557529225204436126138075229920065046072276267720872683401925188765241909578094011492235457562389086437546227765379950795039541443566466488188394876143850484492722319593577628702250198631938770385860635968079740423609670359030930256110437868827716657446107400336257361433679051549739716143967056909114473499572812573740684834928393677517437622936337879623121657184338373102277350099107615909391297378628717324156037628200209767247293788568651906465725078899064006576807949903527014895971698618845434573312600739922762496438485082496425330908067154388650575723542092945244006826311698210477003215402785591186530961522245964146889304547519295152218143609634940606394200400401721216470749287805136053753707839439676581053159885799109358113636389463007894379395868033392465328965846535709272018908407608305304947368686114752217204938157345571196504956031297918837133039730943835071627235507782737222379894267588393107250417562110938859433629018479388196062726772152171000482753859136324266472958438419540474605054325377393702863976)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [160032398925138033782209659294637375836851120501969526017210937516344212881365435457975591184881490676117118909909048660824802317038711316999,571203542558136666567694466512618991993500600505982492888824939821438875801461937313714335728809254429443,53011559360856856585287904925659868458706212235686297595240380746885800708,38332820853848377894411594561647306397127846643275550250217319544258122188464789338843999635087200596182465356549,38332820853848377894411594561647306397127846602832338637578752494763028168619711031571648551067043284394365264646,4714342874379803979978128139015,38332820853848377894411594561647306397127846643275550250217319544258122188464789338843996005653284485099721696008,4679299420635788317188915351763587206680645337259806962595062560395877461989142842479223282683172655032541961,9853441257835905293508649666236291326178483701930956680106295309103925250560004656233533196059005809238057738,9706657346412540716765557128936957761967503542624186688187089623383162186490341628517052008659957765298561803,9780049302124223005137103397586624544072993622277571684146692466243543718525173142375292602359481787268309772,9486481479277493851650918322987957415651033303664031700308281094802017590385847086942330227561385699389317901,9559873434989176140022464591637624197756523383317416696267883937662399122420678600800570821260909721359065870,4679299420635788317188915351763587206680645342196722442653481389679946556209080690215602317559838764171371279,4679299420635788317188915351763587206680645337259806962595062560395877461989710749945707087520003561013486352,21073691127130314086290833895102289518355928254728908213708536142065555951045753467453562331424367900768335008676288535831313,38332820853848377894411594561647306397127846602832338637578752494763028168619710463584947857609996772333873898258,4679299420635788317188915351763587206680645342196722442653481389679946556209080660501414006956057920362619668,38332820853848377894411594561647306397127846602832338637578752494763028168617716865049513998516677748448731177749,38332820853848377894411594561647306397127846602832338637578752494763028168618381397838536250636173314652410848022,38332820853848377894411594561647306397127846602832338637578752494763028168619710625893745917090785678851760562967,38332820853848377894411594561647306397127846602832338637578752494763028168618381397838536251964428964350092485400,314022468434725911711019782649014734005271319370402518119045214062735933280792566813499584761847175772600929269949209,2572472061417274668736674059460728700971182648282337428431217790779486810430389784006560888639900099060330234060296266522,314022468434725911711019782649014734005271319370402518119045140440093709299756336098265811091519711606144441931375387,1191613929833533011846217874807642559637038708784695487690038056111130132881573532226033685600569567322908,38332820853848377894411594561647306397127846602832338637578752494763028168619711031561741401318844131112428610333,8141538270703694170221103742613520822629327571922811921229,329669314667792014031366332639757214543,1633829685685196928285573332783635777019486610964952703612906559771589956348177422755314115476,32298552723571063886619654483269459165114004944555566603837765884761462484148645110682,641556004277703102631236162109353612541768784444680435462163099830852124590656430146602128907185764633584844457223069,147926982289912633158554820328484010799909190278985729095321930518741591692343552336696856646277768097,817224590776764660756003563785805482934650195560080304,74648442579282436683574258317921812939884341430776519673895354657455763423571275659535000703936340919,9112358713291313071725373329824440056138225272311586874254802041491961830757307048043563194622910,330042799737249488999392192,5009572180864874260986595935358283707216138444807546946772507680318787695729351299601111417143536811635745748,84776730019711453048571793124480709158436853785562,22561107407028650713902855583387442415655549180206454140544771648568479821184167103313833458932814159268192780440606362149887]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1507099519836962712390182733860015925405392689036738791946342443627135225728396762067128834329125643268047941504878142451023631302036496279456465995808889502613502324005158924835827258283105859947611485400346787976686668228747345117654858317170540581119115289087569237076163953080967139625560691642668166568123310900233213072034289096930836484313879888804673045242808906251079302476525456863747748766787481547861397267043648298940455233835721000505766990843911917790628697780963434812278876561403075335939976054485387997689402665916864572795909261851345731991133532767024528923686555913842936902762725626578633974345571141171771165554555172730934996443659254068831034415717658144538138557655639803137600730486753857807400498654838965642315677201600981983791754648084991085701851736872244781521355982330960014902809784842441816174419330801827970252464300551640082089866425652645657560219951304263340130755135991112259045121008255619746313894274159563936916288461642925049689727586893784790303648620191146403344222463533432263829503478895550101447065878283421805724923467375153066114562237271783382675137678429027877873721698703076448258123683403625921741152023981432955129112619063278350900969535309532828348400581438770166301768754219248568938394625944664270761217844586195706325862603543513957681426073042884574663686372156552064645138158486091639691593210877128689762740499025120689855661716777779479558844067720379642454891762330110670282080850854167589544733743926675969428357565087934581691415471359794230672498346744187061900543983298934188591759674907980024480778780424945733756804642694177694724326411853189748244862663730788112380303369691531436929639257152277750848619475657368365219620618047356560815676050364193661032695113946766101153275559276699543434050719130425880757954653127412290999995045097606879263131506159539522221818493568117821095076114338923691545802466737418904840875445174306583607194406214064387817850218268910986953708603104267640899126092053495628583281991808145985775038757014467481713739975975016591012178846096883304911695198468064718912306752844888759782916789979761057954965375893242456828016104291736999044710757477709575118673183419493496223744435441093455012374997911192294465414936421095662526225780387734689766465892447574570833480112071518772791636163198145882835072148202030749141835799446679764616010561399316228392544064638153685925121779352576761197703404236536315011759604725127576431960892454039224739123025704764767219811361180216564314172490413725699603066655301055408332959867034438977945574030525533126722814610170349855005137013520653627942873465645794650037725770388859133687923682754321416495806275660724374196792909899254980108640311111191162433093509802031484071500198437412495038123387594641225870667967052063148324379352226969871533111883724204097159800519428084686116296107399223162549606613717693162834684693695313548384061535329114751664457181669225397473565304862802944)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2950293190222260462124427586455191232683696241233515786902761648639057276555266447334029156280185358474015851005975887680964552402148,74648442579282436683574258317921812939884341430776520770378525261860253457155434603030910426664772964,40292175172237674161515,84327082464092573088461935947654162901394197940921234003406630722076101242224969943221983283511115805940418454933,9119562017218133811892898367090448841734573065363691138611149196179264393561932591830296867271080680074880502,75763709111969982732614974552494817925743848154287248138048419014632224037809662993808603085439587382980526581247]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 49243037464630622077714310732546584176687942202929825651833672555534948677693970960783776987242387358422501764261152171726358122748188436783509473200002697498561604399993491622494779636736767392819683097650774817898093795267308772318399572600161655620405923280682317814930148593476661924862255371961579523248981332685943058772997486030964932767489493345170550390265443747862120521177183400922177478783572812726084599590295960985318415623759094939250039092901391513839126695978729732961872151005276730329781074197119130411778807914510294453977723523977679272677671987706605289967348535542307419601349211022234814741416398726186204126039213182757968986247209506181794110931947503491539867915084502112976655924295377749421726750141396492979364203728304209365939924814546945221221950795044252614304309649316939803658425489500531077847415261888057628754012059109674526477141313448691710513456538011731660198087065147737941068842608276284738268664100286055762177182887826970138448627700411347792669842145789706260494811594878797519601544766717585795069134316083852337041846580146642921798742371975679152648133780559946714714911331824638224550099335016542969327401109309848146389164769719965383157965951665673913907867034503172859503124742112040466788248988185080503211754261156418447419435561026923754876101163084432148181553332446964239987749119843034197138687939234290688309055989465570524723458613710767071827913150174586515640436393563836234851269682555534807414408467452736388901359586877045521200862824843805574544748721990208158017060374388705887128788059180588584398314240200141562563087617730949188646916768377145494082207406248829397540779244259572356356959474845519862411850646828176028733100250740866953342702780244889212527778294548799274399280669194474795282634242723199228453437851786392066636627596403133758231107235466089385530184999553764292519320607346078120300739306353355650592070280198988977564862828699874608474696461383502782598133176576386300124162530736710610403458772034778167315579004523568902455566241219585691724882841351065088884296641202449753550797657625452082050837991522163496351736865328521292089122024444793093463224280139785923350563208187586618072887011007026410893760475341468395140106210261693333749964357837248845382567410213184697724654971810550231959544725049324864911470510986970185882773354770528860555118938792063153622564516927469658464138443890658839287642212196646249390737037963569285686337928303659044841037745101611540100768829455997860224117689789506762889725636563141805868081637630221106389519030795365412062905519860245326280136192730361502618791204498926721389468722582633688574152676741834409842165531502198745092312735207482016227429052945952424218246325701370169561910920677569420342686693844656290232267487351126518951999194432837567121789)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [38332820853848377894411594561647306397129282246955602688211065665478132271986777041700482162029309903390583662186,38332820853848377894411594561647306397129282246955602688211065665477998440277045524819469826311799393953203201643,571203542558079628563100018525828516440529856785470287326143170378775710917955337454744497389028058965612,38332820853848377894411594561647306397129282246955602688211065665478087670496379980454199090592764606667571701358,571203542558079628563100018525828516440529856785470287326143170378775710917955337454744587480814500030063,38332820853852205650104762703919684767762152681100782517758142581532304944678139625801753552585045640256203892336,4679299420635788317188915533977729605462754505304268477371557924808164705463865601990786112896494814596540017,4679299420635788317188915351763587206680645337259806962595062560485107670024267879016032869310191824063800946,571203542558079628563100018525828516440529856785470287326143170378775710917955337454744497404423906109043,571203542558120370279883709098155064772339903018591922369803699827845913230658517993043215218875826284148,38332820853848377894411594561647306397129282246955602688211065665478132271986777041700476117105063929464477558389,308697191981920972854659851213393552852370366579561966046065666292397859319951999871839113259836626183000095672954087237637744246,291097237868849393404593697504896751916147994303041317846418205055448415610293073093218161568450762054212948459909868612548142712,4337686864567539022237128165943139502533524523392491923287292249053483995410671496623079098533729357115276035890926954107,12721091906644949179571460813876392361002099785520906414584260735301045533207623296093282661487690553085192030342462677730507437698557578,8511596062154764362641529543729087485551070965003120816228165199328254454392521059032035636651760,189559041062667208605579447953051214829118546627773440101508211117217082622277731571155940739945892162633100572429928688101992178,1166976737669577171995409818522352666249454265772762875050711923100710900729210857283225340929206068029172,38332820853848377894411594561647306397129282246955602688211065665477998440288343962872773295093118863879216146195,34401353679209041055179220847961876,308697191981920972854659851213393552852370366579561966046065666285815640125313969051013718012925209305887357772063417919737014056,38332820853848377894411594561647306397129282246955602688211065665478132271986776798271952836952258761211575904169,2024940593141418256849114904958236383941368542548812463735045526047631165902738070342526412717,38483200975587119861350440295029331694467242576349393576210417491361155903250875167854374742602058311024085411761,36997502126614031998874000266897332,251163716889986576444019779781834306095285171909634037642724925683573351170624263882385335,571203542558079628563100025947378398602867135757702678283823818031914663474045781731747647837592000505784,69726994941178792305626778596475945879185995283100632393862778795758661078152574326047321637274101690,571203542558136669054432302532131705235929352937484309322459094386024655455366840754614599461548702410684,4679299420635788317188915351763587206680753186919904717176278184205202182403826793354372407972980545661544385,951961242420507968279218595999378903112748268454836241596140622246022853543039265510358947335648407824334,40989747231610376969380052618209742164913298748611392295798991441780126481072472734266217334579193250628058040647305020942335]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 141184084744232251867927409543932918028046352788675315803204954493161137964490805321280827904917537277518749716933171702426481744247833686944812510759002990444377879138344855436150885505078421234161265539588604475024010188790288821880969779331391396311702294295604710322172507285267392232662580562215384120656145428256202433142363911926129847715828156853394383593755554288917522626317472438379942199726845898094116696745891688988582551820606491095524155545580802714358006719918840635306074156123896692487257033522837183673664020912470883291057563062603624950301602806340388332677398570482731473382853370937525296224247014345778468437073019633703525340076235588945901161512368855760835729889264163084388309683383299285224360938848627960776132396839006374675075444574562824750934407889118141535832084287559840961302774468562968140812654072992967862758360834647599267673540917875427101481552888597702108197209892536376042225554270727805254171955537511960040611732463311955065839485395552454899988458802306797074518305321866165724814493954260848659256969388367988083184097371091285551050484754427318139459534622810131735273988527745009694405564067915420417567520863914708234560914277232228495497916002878929268701656206494131744157538751186495225440076452622587350033278296903315680021270016582571236277842290583530110707984522785464859995927248363509475172535456367291206569043883215923045762975243398689850942174053453427361843450019750798595478930602007176467050498274401552989548664456665893452557566011087778314760999646982841710027802820864216054614848433245722235008656599463482788353285479175229703654848753877544542357832614544238310173326000643139351985361945539549652473338842763772898793262034996946616303078445121108162423183293012894844156343761749715694472796555308367090357459893833664191010089739812854283608560250787836377371955338818805917635442216535341554801665585916765679829574962581095015163782376734540948223427588443750036873892353534456730411172614263689720059299086144091216368161548859709261520884081234499793011961269157165078999963853662458258379384096237730352688232618491768942099582720729706335926445178339493540047737047839525689908810571790273197748786683130380165681484409804630288769321433110208831628650107199202736709102205268489509520560479810536652669917621315025997294548167988076018361019375022094054591564610982838331723227302140507386000192258903265304934874593546115993288689857919850184214055259742774981872966107074948224598339520888700568903153138802591125178827263854163857108188124811348073046137087376746118228278173155679755778451416900652392267330734310326045832853590563030644889197530571543752870227119533532005814520576084033831566973125983556228358409874563578223472982191322229813189563045539318340947405011377962340158013977835813196843460191943789091738473181117425001358084532002653392845536372923949820529944005382858129466745417458871760617108389217892524356383602325011933184656754915331743978896)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8511596062155614295120453610820265052352314379211052454838700265819772207296418608051417189034115,4697656369090224592450999868856516990135846962506789180502354974141964344141929893554928908481926651447453828,4679299420636255609192683970751382324601693247733953053800800178007079912030701152739549209474762250121226374,4697656369090224592448015625881206186456574047475650110115704937541989367560511355902346583878957082597238919,69726994941178792609183630680191858546014362672164142970779686321332133847598631484402374303125973131,571203542558136669054432302533036330933095885714230957642839468666128327210567157661172861836610523736205,571203542558136671043725248148661858405724491635841660822653148731265732652112076773974359890551436847246,4697656369090224592449507595590436451008777820420128010212423484493019731524085664587949918408652168519329935,571203542558136669054432302509515289784195499048558300420828545541874862890256169201336371840417934715024,4697656369090224592447518302644797306538368060691873570151571443067307137091481847653442414907452709882931347,571203542558136666567694525798168902422688786581980340222885160355956534629192472293105552346673768933525,4697656369090224592446523656171977731155845526931247085171820747588235645219442880726590961426576968266131606,656327998529549392757417173262578714747256535070292928401651340766962566284603688442404001771030331767931000217250032,1039013191181001509110852269231700230577464730844828927068791890722295244553740635091239020797,303082807343622610384487195272924113150,573444380992459056695678657873493588690835368868148261135800662220930892009742187118705789602985039472896,4679299420636288996210346800032684453098130937017418389995079315784582961550899835077542991279650146443438383,4697656369090224592450004918826839905271012577271576913586184479899498136399742009908479872292756845171419440,8511596062154764362619818306141207601611110207401804240640862598767949829614858136662638168484159,69726994941178792669892033559485072147189301338261306288256321542163616910768769771567639106628462912,21073691127130314086290833895102289518355928254728908213708536142065555951045753110619861083451467480473942889508688327977282,308697191981920972854659851213393552852370366579561966046065666300626185575580159577751730153669549289215036102618877950798440771,1841225312573934518293061912782276257037528589813804945129285141923599028639482005846480967483987216784298127771925940283800029342023,69726994941171829658581546136154589673201554657922690220193337162098957943609104215301215545142126958,2662071610076708925363058020495898592840517402644454359257481621382230802688471111187934836042524851789659554004404574096152047233400,69726994941178792305626765931716185534561879094298660072353779422399188091939615156473648084106193280,4679299420635788317188915412560923841354687554734335842743372229244770722353961859669849461584118459601627560,314022468434757268685658183482908215153684137856790379878595320321553959633434859679238797810620137339388634329098729,69726994941178792305626755979839503459209860674604429090715589031809281366887582522986302882214685176,314022468434757268685658183482908215094387731996310387049662419391171722483074021005461486799129630233967882852739583]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3770852908519913101724667529604612924100587921170136116779184937981934034122215502626104439937123545617523348462802085879218667398125352004917445964763560113092706436871812801745166639623492081428973289452535549316405506459053663874604852560768894676264178777596758456458803929282121556524370253582903924107034365874293671718660828354759600096483104622644345688795026913731311192382025939356724545735991758904072612721030125231165152141871251681888664812965460278516507572765990872565344257306847363638661606687213485120756325717503743544685203185175582236570597739448895474721445047619184543404851497603899673645483799114007097874109874972120478226318703699811213935482241106811701655312914139880812198146209996917585054007911977712453760640052877161433587511770781925777667323514156900509727046274336423083718601471827584234109547743124861123273262009713332269508825352985171619174897641728124654514416057454465259222038062024210662639222557456545176397901887211418199520850845477382534729343292490540490679963286501153396845477105747958409336089070805198006765319139777046928838974722001855367789254697332587283861572488534743304895880176851642634237682720456943229381233104313846359588779467304180876684412164238102076590609443371975791600728374584058203072579972852791458165255727020594889876809897648358845277192987259540088534496617410980401529385679604565929513800450674573197334724136252244977158097282487633815002452646425717883963252848102177394182087805623436647395229635527320215220798342577664022722570669234843491396992582566647985071885566911094894926681701846317315814977940325399020615345534989720138416626298207320507203092468680130647726103572137353352045306669067877060885994114413018299439850066522664889336936290689337314083720795874025002661043887862264646729385882017301960140867544328714751482765143049369478086600099599470518233719842246392514104559310039153189723197480833812432998065209991762344141339560550611330431394579040852449042129473071382031993980365629608150663480572893037332315550974813069142838263791103974447362218514470215221807987783135027015378717268200504463611019627417925140764729693970256947417135590943998449696923967886364719518858875975207016917794773074871637230935328578162108998755366277322285305551311280543378931290328963913142868571239792966580993309471085977818565846503542337399643016471578030293489283523507572427394702853018756334175959590081167648347629435094352326640416579440809828539038395571433445491521497724332481776370331895039854688866418045382366895890488126391929445237915902921080022666524975123034961869868682906226159460902044228301037928125174123122022545146760314028015719688095331332454018933860205576742378501512485317458489110904763423396767601580280890538994385578982683682443179985429890329389500850247183107700188173887499676168736897319729030999484321962982237361492662301629593166963185264752907703523624048403455832612604273574627464265281344587901892083675759156591826215730381011943716)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1039013191181001509108864444944317286063794133990036297497963637769453060976842921007474912022,36997413005813306805476158987315991,43962794396612949104971104658472407351191285866998371286731386909470815607238805999368863645741739212219557233798021363378971,1039013191181105260634820997414581529188303058315924827363376258657176566287601485068558773185,429102029690206727366015719988154740156689148884392979796824177915486287733283291919841671750170672343205231568043937304441345906707466968336903854243294207]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 11338127199127054127027748942122927403674279333801870969440202493552263596262729941694351485330750487431181797499966175082393799199688980290570292008653413959923272500318810253558626586063305195648508158827619675011298971291085411169634443494270269044187412315139607540993218049577314242946604277388227444125673983439841973407322436307792424941387699020645553065145612786656707660228645102786134037538552601118848580209056073008663416130135427000606063349750522385684607759937558796068410462590906943041396059949851826976529910104172308370901988389910758346158472352058884046795473615643103992383064984890137222881358584561594414887453412473298952096559461314230730971244383023767045949241445947809009176376043131538478903383570212082212772241860608478817534317074646320319359495979618330535521880333962240685011628699992913673127130095073823144681223671597752974812278256558155105272648758710147168236092463325436230752073998299559790876574419967867522749961006872499216960634503593989322718640266272561266394524078286544017690808844354679171968079996838043984094986590704470170875805745799054999192420100320331780345289114949310277886388171340484802928228186115459604087100842643758249111105454631501445121889758830371971909895731104438309348526920417310481709622982945260299576814128166583061141402625918821612450095176163626141375209123639856834359478159094090179259609301237470341145316301170294734800067622262834758199245791200637939190698560582150107677151330204353823549271712079784496454483880114393826183999495870821306473631468052887450826541167162052588371793539645248705472975475919152766590392825747988343103251704537353023604425881240930364175581403762507406518182240564675222165234719393791448571331666784819718838695283918867012969888049557693834452800487210695461239619360915957060564081868972440529162616335170211850191745062324544121216387658496038411242113662774333678911264055348768927072970977249097770908789864554976916968839317832330787055480496616529848535642255664344307596253973427043094389901773953588455414833711372584000509239957388369062807903883726085245960963363585555386196744419669836932538080647276752198504165567744466317133426997080721926302116973559958584403568941528004794736026907881487760119037132310449190018432941317625978516116846109227355680148109577658167958711392580357975526758336360314656679283363856645676473943787839253244053530783392555094426678060316581525125142155779457705125358816379222266652317230818395803875786288373008388313816323816797127922486556100397191660430836362893947079279778222460916883446588239107724425895601170279560627102532736062730333099601187446056821562628793764811863350602042320239576552276557428801077250565957277671124613288372704148580540844766002222728774464289786687548983299070302139779056554211017312637800838969)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [126832664939087098279890679314491856208959244871830602721919389376153937981384396229422212]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 133 s14 11264 (Replay.Compact.unpack 133 11264 180023802688629031007019692094532356761205526471879900316194285880912836482120960850242730107408628175686484775724216748006828348324770022959411707819733413408505716937550466460080029979333442355232810113383439860816189231012213042484967226280774491071293069282252107670737962566524625276011518061947006732036419071920107862062537008423802010148816395888083455668836947590198872146202741949734419748899520212067436661608118219472626174218301708283536781057981749025961816148899484502572482496259600044691304853035031121440357155543713904588098642772779770213161267391311930958671537250818676683151183263493417431891521124963334332657247284140887765681438332767742978022653939912418829673626536526882091338788)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228267031274010675236961915780026138902836059438682464663633928 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11396
  rw [show get s15 11396 = 62419173374090228267031274010675236961915780026138902836059438682464663633928 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228267031274010675236961915780026138902836059438682464663633928)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228267031274010675236961915780026138902836059438682464663633928 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228267031274010675236961915780026138902836059438682464663633928 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  have b80 : total t p u 80 = true := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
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
    exact eq.mpr (j3.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b49 b56 b60 b61 b62 b65 b76 b77 b80 b86 b91 b112 b113 b124 b125 b127
