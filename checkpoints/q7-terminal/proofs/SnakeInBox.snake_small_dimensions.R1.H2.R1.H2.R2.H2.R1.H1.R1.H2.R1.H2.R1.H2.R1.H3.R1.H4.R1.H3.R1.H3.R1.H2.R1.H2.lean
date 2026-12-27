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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4276487)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374791) (leaf 13745036271623)) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 18143619719177) (leaf 48933166587913)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43433863536647)))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4260111)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342031) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 683387635040142857783157604356)) (.fork (leaf 683387635040142859982382211090) (leaf 31339638366229))) (.fork (.fork (leaf 48933971894293) (leaf 4325653)) (.fork (leaf 4342037) (.fork (leaf 30238650343447) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832446984199) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)))) (.fork (.fork (leaf 48934106112023) (leaf 4210967)) (.fork (leaf 13745439023113) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809))))) (.fork (.fork (.fork (leaf 85214231765019) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4292893)) (.fork (leaf 34636696870935) (leaf 34636696870927))) (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4374815)) (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 18143888220177))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342700049)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54429248413699)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4358439))))) (.fork (.fork (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 34637770743847) (.fork (leaf 34637770711055) (leaf 747768376060085867642511212558)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 4374831) (leaf 26941189365801))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 35737416605713)))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4374835)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 4243765) (leaf 4374837)) (.fork (leaf 34638307680295) (.fork (leaf 65424633258023) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 4210999)))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (.fork (leaf 35737953443865) (leaf 34638576115739)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535)))) (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 792339658304644127970357018656)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535388905541) (leaf 47834058006599)) (.fork (leaf 43435608825863) (leaf 47833655336967))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 52232641437767) (leaf 4211015))))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 57730333745221)) (.fork (leaf 57730333810761) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 4227401)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4342089) (leaf 4391241))) (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4342091) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 43435743043599) (leaf 61029271330891))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 44535523156041) (leaf 44535523155985))))) (.fork (.fork (.fork (leaf 44535523123217) (leaf 44535388905489)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4211027) (leaf 4325715)))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507588)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815667870933741150711365654) (leaf 4211031)) (.fork (leaf 48934106603593) (leaf 48934106603545))) (.fork (.fork (leaf 48934106505241) (leaf 48933972287513)) (.fork (leaf 53332287234073) (.fork (leaf 51133398212635) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 51133398294605)) (.fork (leaf 68725718605901) (.fork (leaf 68725718556749) (leaf 68725718491165)))) (.fork (.fork (leaf 52232641437727) (leaf 4366867)) (.fork (leaf 124801751228515) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 57731139264549))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65427854876743) (.fork (leaf 57731273269289) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 891386950410734484999266664488) (leaf 4276585)) (.fork (leaf 4391273) (.fork (leaf 61030076801099) (leaf 58830516477995)))) (.fork (.fork (leaf 59930564993069) (leaf 68726792233005)) (.fork (leaf 4334095) (.fork (leaf 65428660183123) (leaf 65428660183091)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727329415221) (leaf 68727329169461))) (.fork (.fork (leaf 926053502972490749277473914966) (leaf 4211063)) (.fork (leaf 4301323) (.fork (leaf 68727732068443) (leaf 68727732068411))))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595)))) (.fork (.fork (leaf 137997098901563) (leaf 70926889607261)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4268551) (leaf 4235779)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 950815326183454877938036244544) (leaf 4227457)) (.fork (leaf 4325761) (leaf 74225961426947))) (.fork (.fork (leaf 80823031193603) (leaf 80823165411331)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4538757) (leaf 78624276406403))) (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 92918464454789)) (.fork (leaf 110512261111941) (.fork (leaf 970605442699177659059233914888) (leaf 4456841)))) (.fork (.fork (leaf 4505993) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 980510172086854270676569718796) (leaf 4505997)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4571535)) (.fork (leaf 88520417992841) (.fork (leaf 114908697059465) (leaf 88520417992721)))) (.fork (.fork (leaf 88520417976337) (leaf 114909770817673)) (.fork (leaf 97317584773137) (.fork (leaf 114909770817553) (leaf 990414902064831194602836918288)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 88, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 134704470073493) (leaf 1005262323854377006304043515926)))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4538775) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4571547))) (.fork (.fork (leaf 88521223397517) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123705863938193) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454609) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 96218610196615))) (.fork (.fork (leaf 127005338443943) (leaf 127004935774343)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4555175)) (.fork (leaf 4571559) (.fork (leaf 101716168335497) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 131403384741935))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4506031) (.fork (leaf 4571567) (leaf 97318524526761)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 133603213615283))))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (.fork (leaf 4424117) (leaf 4440501)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4571573) (leaf 106115288703145))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (.fork (leaf 141303955857593) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 140200686117051)))) (.fork (.fork (leaf 140200686117039) (leaf 140200551866543)) (.fork (leaf 140200551768223) (.fork (leaf 106115691389089) (leaf 106115288670369)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 125908377182341)) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4506053) (leaf 127008023044231)) (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 1124119076506712518494186946630) (leaf 122609976598727)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [106, 114, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538823) (leaf 4587975)) (.fork (leaf 1134023806189555049689116655690) (leaf 4506059))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839))))) (.fork (.fork (.fork (leaf 140203773386959) (leaf 4407759)) (.fork (leaf 4587983) (.fork (leaf 132505178595529) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353741) (.fork (leaf 132506252353737) (leaf 123709085524113)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 120410953392339)) (.fork (leaf 133605092925651) (leaf 134705007206611))) (.fork (.fork (leaf 134704470319301) (leaf 134705007206597)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629216065251710269030484) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (leaf 136905641107669) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)))) (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)) (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 4538839)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (leaf 136904298930389))) (.fork (.fork (leaf 136904298930377) (leaf 141303956119769)) (.fork (leaf 138003542139035) (.fork (leaf 138003407790235) (leaf 123709890978005))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 140202833862863) (.fork (leaf 140202833862815) (leaf 140202699579599)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 123710025113761)) (.fork (leaf 123709890896033) (leaf 123709622460577))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 133606032564323) (.fork (leaf 133606166782051) (leaf 127008828317795)))) (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 135805726941411) (leaf 131407143526567))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4588007) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136904835899561)))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 141303956250857)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 132507057873069) (leaf 132507057823917))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058063))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485231)))) (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 141304358904047) (.fork (leaf 132507192107241) (leaf 141303419363565)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 135805995344051) (.fork (leaf 138005018599603) (leaf 136905641320661)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 134706483601589)) (.fork (leaf 136905641205973) (leaf 136905641074869))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 141304358969591))))) (.fork (.fork (.fork (leaf 136905775554793) (leaf 136905775456441)) (.fork (leaf 136905641238745) (.fork (leaf 136905641107641) (leaf 136904835801273)))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 140204578889967) (leaf 140204310388927)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (leaf 4456959))) (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 4555263) (.fork (leaf 141304358969585) (leaf 141304358969569))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904033)) (.fork (leaf 141304358904001) (.fork (leaf 141303956250849) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2089087) (.fork (leaf 2105473) (leaf 96216998600721)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 138000722780211)) (.fork (leaf 138003138699351) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 14362001419) (.fork (leaf 16107044875) (leaf 16107266160)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),⟨(jointC h 4 0 19 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 42 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 131951059927056) (leaf 10201751576)) (.fork (leaf 1335443) (.fork (leaf 11275493416) (leaf 11678146606)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 1 16 1 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (leaf 1597587))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 113259898847256) (leaf 117657945423896)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩⟩,⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 19 0 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩,⟨(jointC h 11 0 32 1 (by decide)),⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 11274616867)) (.fork (leaf 11275624488) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 105564391079976) (.fork (leaf 11274838056) (leaf 13087604776)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 55 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩,⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩,⟨(jointC h 19 0 31 0 (by decide)),⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (leaf 131952670539816))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 100067638165556)))) (.fork (.fork (leaf 105565196386356) (leaf 13087703092)) (.fork (leaf 117659824472116) (.fork (leaf 131953475846196) (leaf 105565330604086)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩,⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 113262583201856) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 13825065027) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 117661569302606)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 117661971955796)) (.fork (leaf 131955623329876) (leaf 131955757547606))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163))))) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947)))) (.fork (.fork (leaf 3285131) (leaf 3481739)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3793035)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 11 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 4137099) (leaf 18858770448))) (.fork (.fork (leaf 19932512272) (leaf 20737818640)) (.fork (leaf 20872036368) (.fork (leaf 21543125008) (leaf 22079995920))))) (.fork (.fork (.fork (leaf 22348431376) (leaf 23019520016)) (.fork (leaf 26106527760) (.fork (leaf 28522446864) (leaf 28925100048)))) (.fork (.fork (leaf 30133059600) (leaf 31475236880)) (.fork (leaf 32683196432) (.fork (leaf 33354285072) (leaf 33891155984)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 26 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 37 0 (by decide)),(endpointC h 7 0 42 0 (by decide))⟩,⟨(endpointC h 7 0 1 1 (by decide)),⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 41 1 (by decide))⟩,⟨(endpointC h 7 0 50 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34293809168) (leaf 2236563)) (.fork (leaf 2302099) (leaf 2433171))) (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2629779) (.fork (leaf 2695315) (leaf 2793619))))) (.fork (.fork (.fork (leaf 3481747) (leaf 3530899)) (.fork (leaf 3580051) (.fork (leaf 3678355) (leaf 3842195)))) (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 18321965080) (.fork (leaf 19932577816) (leaf 21543190552)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 62 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 35 0 (by decide)),(endpointC h 8 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 11 0 7 0 (by decide)),⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080061464) (leaf 22348496920)) (.fork (leaf 28522512408) (leaf 28925165592))) (.fork (.fork (leaf 30133125144) (leaf 33354350616)) (.fork (leaf 34293874712) (.fork (leaf 2236451) (leaf 2236579))))) (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2531363) (leaf 2629667)))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2727971) (.fork (leaf 3285155) (leaf 3481763)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 35 0 (by decide)),(endpointC h 11 0 37 0 (by decide))⟩,⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩,⟨(endpointC h 11 0 62 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3940515) (leaf 4186275))) (.fork (.fork (leaf 18322096168) (leaf 18858967080)) (.fork (leaf 19932708904) (.fork (leaf 21543321640) (leaf 22080192552))))) (.fork (.fork (.fork (leaf 22348628008) (leaf 26106724392)) (.fork (leaf 26912030760) (.fork (leaf 28925296680) (leaf 29327949864)))) (.fork (.fork (leaf 30133256232) (leaf 31072780328)) (.fork (leaf 31475433512) (.fork (leaf 32280739880) (leaf 33354481704)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 62 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 11 0 (by decide))⟩,⟨(endpointC h 19 0 19 0 (by decide)),⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 1 1 (by decide))⟩,⟨(endpointC h 19 0 7 1 (by decide)),⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 38 1 (by decide))⟩,⟨(endpointC h 19 0 41 1 (by decide)),⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34294005800) (leaf 18322145326)) (.fork (leaf 18859016238) (leaf 19932758062))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (.fork (leaf 26912079918) (leaf 28791128110))))) (.fork (.fork (.fork (leaf 30133305390) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 34294054958)))) (.fork (.fork (leaf 18322194484) (leaf 18859065396)) (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 22080290868)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 62 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 37 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 11 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 28925394996)) (.fork (leaf 30133354548) (leaf 33891450932))) (.fork (.fork (leaf 34294104116) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 20201259062) (leaf 20738129974))))) (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22348742710) (.fork (leaf 22482960438) (leaf 26912145462)))) (.fork (.fork (leaf 28522758198) (leaf 29328064566)) (.fork (leaf 30133370934) (.fork (leaf 31072895030) (leaf 33354596406)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 62 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 21 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 37 0 (by decide)),⟨(endpointC h 26 0 38 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 25 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 38 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891467318) (leaf 34294120502)) (.fork (leaf 17516986432) (leaf 17651204160))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 19932905536) (.fork (leaf 20738211904) (leaf 21543518272))))) (.fork (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 25570050112) (.fork (leaf 26106921024) (leaf 26912227392)))) (.fork (.fork (leaf 28522840128) (leaf 28925493312)) (.fork (leaf 29328146496) (.fork (leaf 30133452864) (leaf 32280936512)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 26 0 62 1 (by decide))⟩,⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 2 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩,⟨(endpointC h 31 0 61 0 (by decide)),⟨(endpointC h 31 0 1 1 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩,⟨(endpointC h 31 0 25 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 2236483) (leaf 2236611))) (.fork (.fork (leaf 2302019) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2547907) (leaf 2629699))))) (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2728003) (.fork (leaf 2744387) (leaf 3285187)))) (.fork (.fork (leaf 3481795) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3793091) (leaf 3940419)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩,⟨(endpointC h 32 1 19 0 (by decide)),⟨(endpointC h 32 1 26 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4137155) (leaf 4186307))) (.fork (.fork (leaf 18322407502) (leaf 18859278414)) (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 22080503886))))) (.fork (.fork (.fork (leaf 26912342094) (leaf 28925608014)) (.fork (leaf 30133567566) (.fork (leaf 33354793038) (leaf 34294317134)))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 20335722580) (.fork (leaf 21543682132) (leaf 26912391252)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 62 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 22 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925657172) (leaf 30133616724)) (.fork (leaf 34294366292) (leaf 18322473046))) (.fork (.fork (leaf 19933085782) (leaf 20335738966)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 22349004886))))) (.fork (.fork (.fork (leaf 26912407638) (leaf 28925673558)) (.fork (leaf 30133633110) (.fork (leaf 32281116758) (leaf 33354858582)))) (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 19933298800) (.fork (leaf 20201734256) (leaf 20738605168)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 22 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 62 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 22 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 22 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩,⟨(endpointC h 55 0 19 0 (by decide)),⟨(endpointC h 55 0 21 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 22349217904) (leaf 22886088816))) (.fork (.fork (leaf 23020306544) (leaf 26912620656)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29328539760))))) (.fork (.fork (.fork (leaf 30133846128) (leaf 31073370224)) (.fork (leaf 31476023408) (.fork (leaf 31610241136) (leaf 32281329776)))) (.fork (.fork (leaf 33891942512) (leaf 34294595696)) (.fork (leaf 46843117578) (.fork (leaf 8176315) (leaf 46977351692)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩,⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 42 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 38 1 (by decide))⟩,⟨(endpointC h 55 0 41 1 (by decide)),⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 62 1 (by decide))⟩,⟨(missingC h 4 (by decide)),⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide)),(missingC h 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69532967613) (leaf 8782861)) (.fork (leaf 47245819920) (leaf 74499629761))) (.fork (.fork (leaf 47380054034) (leaf 77050077891)) (.fork (leaf 9700477) (.fork (leaf 9995425) (leaf 10290373))))) (.fork (.fork (.fork (leaf 10585321) (leaf 10880269)) (.fork (leaf 11175217) (.fork (leaf 11470165) (leaf 48453926946)))) (.fork (.fork (leaf 96514024147) (leaf 48588161060)) (.fork (leaf 99064472277) (.fork (leaf 12387781) (leaf 12682729)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide) (by decide))⟩,⟨(missingC h 7 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide))⟩⟩,⟨⟨(missingC h 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 4 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 4 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 4 (by decide) (by decide)),(missingC h 16 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 5 (by decide)),(missingC h 17 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 6 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 6 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48990863402) (leaf 106447348443)) (.fork (leaf 13289011) (leaf 13583959))) (.fork (.fork (leaf 13878907) (leaf 14173855)) (.fork (leaf 14468803) (.fork (leaf 14763751) (leaf 15058699))))) (.fork (.fork (.fork (leaf 50064736314) (leaf 125911294699)) (.fork (leaf 50198970428) (.fork (leaf 128461742829) (leaf 15976315)))) (.fork (.fork (leaf 16271263) (leaf 50601672770)) (.fork (leaf 135844618995) (.fork (leaf 16877545) (leaf 17172493)))))) :=
  ⟨⟨⟨⟨(missingC h 20 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 7 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 7 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 7 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 7 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 28 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 8 (by decide))⟩,⟨(missingC h 29 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 9 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 9 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 9 (by decide) (by decide)),(missingC h 32 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 10 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 10 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17467441) (leaf 17762389)) (.fork (leaf 18057337) (leaf 18352285))) (.fork (.fork (leaf 18647233) (leaf 18942181)) (.fork (leaf 19237129) (.fork (leaf 19532077) (leaf 19827025))))) (.fork (.fork (.fork (leaf 52212482138) (leaf 164973421323)) (.fork (leaf 52346716252) (.fork (leaf 167523869453) (leaf 20744641)))) (.fork (.fork (leaf 21039589) (leaf 21334537)) (.fork (leaf 52883652708) (.fork (leaf 177322959637) (leaf 21940819)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 10 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 10 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 10 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 10 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 10 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 44 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 11 (by decide))⟩,⟨(missingC h 45 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 12 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 12 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 12 (by decide) (by decide))⟩,⟨(missingC h 49 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 13 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 13 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53152120936) (leaf 182289621785)) (.fork (leaf 53286355050) (leaf 184840069915))) (.fork (.fork (leaf 22858435) (leaf 53554823278)) (.fork (leaf 189806732063) (.fork (leaf 23464717) (leaf 53823291506))))) (.fork (.fork (.fork (leaf 194773394211) (leaf 24070999)) (.fork (leaf 54091759734) (.fork (leaf 199740056359) (leaf 24677281)))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(missingC h 51 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide))⟩,⟨(missingC h 52 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 15 (by decide) (by decide)),(missingC h 54 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide)),(missingC h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide))⟩,⟨(missingC h 58 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4276487)))))) (.fork (.fork (.fork (.fork (leaf 4374791) (leaf 13745036271623)) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 18143619719177) (leaf 48933166587913))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43433863536647)))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (.fork (leaf 61028197326863) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4342031) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 683387635040142857783157604356)) (.fork (leaf 683387635040142859982382211090) (leaf 31339638366229))) (.fork (.fork (leaf 48933971894293) (leaf 4325653)) (.fork (leaf 4342037) (.fork (leaf 30238650343447) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832446984199) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)))) (.fork (.fork (leaf 48934106112023) (leaf 4210967)) (.fork (leaf 13745439023113) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))))) (.fork (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809))))) (.fork (.fork (.fork (leaf 85214231765019) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4292893)) (.fork (leaf 34636696870935) (leaf 34636696870927))) (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4374815)) (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 18143888220177))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342700049)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54429248413699)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 34638307647527) (leaf 4358439))))) (.fork (.fork (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 34637770743847) (.fork (leaf 34637770711055) (leaf 747768376060085867642511212558)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4358447) (.fork (leaf 4374831) (leaf 26941189365801))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 35737416605713)))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4374835))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 4243765) (leaf 4374837)) (.fork (leaf 34638307680295) (.fork (leaf 65424633258023) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 4210999)))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (.fork (leaf 35737953443865) (leaf 34638576115739)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535)))) (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 792339658304644127970357018656)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261)))))) (.fork (.fork (.fork (.fork (leaf 44535388905541) (leaf 47834058006599)) (.fork (leaf 43435608825863) (leaf 47833655336967))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 52232641437767) (leaf 4211015))))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 57730333745221)) (.fork (leaf 57730333810761) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 4227401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4342089) (leaf 4391241))) (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4342091) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))))) (.fork (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 43435743043599) (leaf 61029271330891))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 44535523156041) (leaf 44535523155985))))) (.fork (.fork (.fork (leaf 44535523123217) (leaf 44535388905489)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4211027) (leaf 4325715)))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507588)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 846815667870933741150711365654) (leaf 4211031)) (.fork (leaf 48934106603593) (leaf 48934106603545))) (.fork (.fork (leaf 48934106505241) (leaf 48933972287513)) (.fork (leaf 53332287234073) (.fork (leaf 51133398212635) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 51133398294605)) (.fork (leaf 68725718605901) (.fork (leaf 68725718556749) (leaf 68725718491165)))) (.fork (.fork (leaf 52232641437727) (leaf 4366867)) (.fork (leaf 124801751228515) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)))))) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 57731139264549))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65427854876743) (.fork (leaf 57731273269289) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 891386950410734484999266664488) (leaf 4276585)) (.fork (leaf 4391273) (.fork (leaf 61030076801099) (leaf 58830516477995)))) (.fork (.fork (leaf 59930564993069) (leaf 68726792233005)) (.fork (leaf 4334095) (.fork (leaf 65428660183123) (leaf 65428660183091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727329415221) (leaf 68727329169461))) (.fork (.fork (leaf 926053502972490749277473914966) (leaf 4211063)) (.fork (leaf 4301323) (.fork (leaf 68727732068443) (leaf 68727732068411))))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 68727732002907)) (.fork (leaf 68727732002875) (.fork (leaf 137997098901611) (leaf 137997098901595)))) (.fork (.fork (leaf 137997098901563) (leaf 70926889607261)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4268551) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 950815326183454877938036244544) (leaf 4227457)) (.fork (leaf 4325761) (leaf 74225961426947))) (.fork (.fork (leaf 80823031193603) (leaf 80823165411331)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4538757) (leaf 78624276406403))) (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 92918464454789)) (.fork (leaf 110512261111941) (.fork (leaf 970605442699177659059233914888) (leaf 4456841)))) (.fork (.fork (leaf 4505993) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 980510172086854270676569718796) (leaf 4505997)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4571535)) (.fork (leaf 88520417992841) (.fork (leaf 114908697059465) (leaf 88520417992721)))) (.fork (.fork (leaf 88520417976337) (leaf 114909770817673)) (.fork (leaf 97317584773137) (.fork (leaf 114909770817553) (leaf 990414902064831194602836918288))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 134704470073493) (leaf 1005262323854377006304043515926)))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4538775) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4571547))) (.fork (.fork (leaf 88521223397517) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123705863938193) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454609) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 99517413531813) (leaf 95119098552453))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 96218610196615))) (.fork (.fork (leaf 127005338443943) (leaf 127004935774343)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4555175)) (.fork (leaf 4571559) (.fork (leaf 101716168335497) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))))) (.fork (.fork (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 131403384741935))))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4506031) (.fork (leaf 4571567) (leaf 97318524526761)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 133603213615283))))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (.fork (leaf 4424117) (leaf 4440501)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4571573) (leaf 106115288703145))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280873)) (.fork (leaf 136902151184553) (.fork (leaf 141303955857593) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 103916399665325) (.fork (leaf 106115557138605) (leaf 140200686117051)))) (.fork (.fork (leaf 140200686117039) (leaf 140200551866543)) (.fork (leaf 140200551768223) (.fork (leaf 106115691389089) (leaf 106115288670369)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 125908377182341)) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4506053) (leaf 127008023044231)) (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 1124119076506712518494186946630) (leaf 122609976598727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538823) (leaf 4587975)) (.fork (leaf 1134023806189555049689116655690) (leaf 4506059))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839))))) (.fork (.fork (.fork (leaf 140203773386959) (leaf 4407759)) (.fork (leaf 4587983) (.fork (leaf 132505178595529) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353741) (.fork (leaf 132506252353737) (leaf 123709085524113)))))) (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 120410953392339)) (.fork (leaf 133605092925651) (leaf 134705007206611))) (.fork (.fork (leaf 134704470319301) (leaf 134705007206597)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629216065251710269030484) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (leaf 136905641107669) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)))) (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)) (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 4538839))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (leaf 136904298930389))) (.fork (.fork (leaf 136904298930377) (leaf 141303956119769)) (.fork (leaf 138003542139035) (.fork (leaf 138003407790235) (leaf 123709890978005))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 140202833862863) (.fork (leaf 140202833862815) (leaf 140202699579599)))))) (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 123710025113761)) (.fork (leaf 123709890896033) (leaf 123709622460577))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 133606032564323) (.fork (leaf 133606166782051) (leaf 127008828317795)))) (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 135805726941411) (leaf 131407143526567))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1203352075904991068102371623014) (.fork (leaf 4588007) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136904835899561)))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 141303956250857)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 132507057873069) (leaf 132507057823917))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058063))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773485231)))) (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 141304358904047) (.fork (leaf 132507192107241) (leaf 141303419363565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 135805995344051) (.fork (leaf 138005018599603) (leaf 136905641320661)))))) (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 134706483601589)) (.fork (leaf 136905641205973) (leaf 136905641074869))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 141304358969591))))) (.fork (.fork (.fork (leaf 136905775554793) (leaf 136905775456441)) (.fork (leaf 136905641238745) (.fork (leaf 136905641107641) (leaf 136904835801273)))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 4465183) (.fork (leaf 140204578889967) (leaf 140204310388927)))))) (.fork (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (leaf 4456959))) (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 4555263) (.fork (leaf 141304358969585) (leaf 141304358969569))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904033)) (.fork (leaf 141304358904001) (.fork (leaf 141303956250849) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2089087) (.fork (leaf 2105473) (leaf 96216998600721))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 138000722780211)) (.fork (leaf 138003138699351) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 14362001419) (.fork (leaf 16107044875) (leaf 16107266160)))))) (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 131951059927056) (leaf 10201751576)) (.fork (leaf 1335443) (.fork (leaf 11275493416) (leaf 11678146606)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (leaf 1597587))) (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 113259898847256) (leaf 117657945423896)))))) (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 11274616867)) (.fork (leaf 11275624488) (leaf 11677319203))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 105564391079976) (.fork (leaf 11274838056) (leaf 13087604776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (leaf 131952670539816))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 100067638165556)))) (.fork (.fork (leaf 105565196386356) (leaf 13087703092)) (.fork (leaf 117659824472116) (.fork (leaf 131953475846196) (leaf 105565330604086)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 113262583201856) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 13825065027) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 117661569302606)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 117661971955796)) (.fork (leaf 131955623329876) (leaf 131955757547606))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2301963) (.fork (leaf 2433035) (leaf 2433163))))) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947)))) (.fork (.fork (leaf 3285131) (leaf 3481739)) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3793035)))))) (.fork (.fork (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 4137099) (leaf 18858770448))) (.fork (.fork (leaf 19932512272) (leaf 20737818640)) (.fork (leaf 20872036368) (.fork (leaf 21543125008) (leaf 22079995920))))) (.fork (.fork (.fork (leaf 22348431376) (leaf 23019520016)) (.fork (leaf 26106527760) (.fork (leaf 28522446864) (leaf 28925100048)))) (.fork (.fork (leaf 30133059600) (leaf 31475236880)) (.fork (leaf 32683196432) (.fork (leaf 33354285072) (leaf 33891155984))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34293809168) (leaf 2236563)) (.fork (leaf 2302099) (leaf 2433171))) (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2629779) (.fork (leaf 2695315) (leaf 2793619))))) (.fork (.fork (.fork (leaf 3481747) (leaf 3530899)) (.fork (leaf 3580051) (.fork (leaf 3678355) (leaf 3842195)))) (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 18321965080) (.fork (leaf 19932577816) (leaf 21543190552)))))) (.fork (.fork (.fork (.fork (leaf 22080061464) (leaf 22348496920)) (.fork (leaf 28522512408) (leaf 28925165592))) (.fork (.fork (leaf 30133125144) (leaf 33354350616)) (.fork (leaf 34293874712) (.fork (leaf 2236451) (leaf 2236579))))) (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2531363) (leaf 2629667)))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2727971) (.fork (leaf 3285155) (leaf 3481763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3940515) (leaf 4186275))) (.fork (.fork (leaf 18322096168) (leaf 18858967080)) (.fork (leaf 19932708904) (.fork (leaf 21543321640) (leaf 22080192552))))) (.fork (.fork (.fork (leaf 22348628008) (leaf 26106724392)) (.fork (leaf 26912030760) (.fork (leaf 28925296680) (leaf 29327949864)))) (.fork (.fork (leaf 30133256232) (leaf 31072780328)) (.fork (leaf 31475433512) (.fork (leaf 32280739880) (leaf 33354481704)))))) (.fork (.fork (.fork (.fork (leaf 34294005800) (leaf 18322145326)) (.fork (leaf 18859016238) (leaf 19932758062))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (.fork (leaf 26912079918) (leaf 28791128110))))) (.fork (.fork (.fork (leaf 30133305390) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 34294054958)))) (.fork (.fork (leaf 18322194484) (leaf 18859065396)) (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 22080290868))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 28925394996)) (.fork (leaf 30133354548) (leaf 33891450932))) (.fork (.fork (leaf 34294104116) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 20201259062) (leaf 20738129974))))) (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22348742710) (.fork (leaf 22482960438) (leaf 26912145462)))) (.fork (.fork (leaf 28522758198) (leaf 29328064566)) (.fork (leaf 30133370934) (.fork (leaf 31072895030) (leaf 33354596406)))))) (.fork (.fork (.fork (.fork (leaf 33891467318) (leaf 34294120502)) (.fork (leaf 17516986432) (leaf 17651204160))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 19932905536) (.fork (leaf 20738211904) (leaf 21543518272))))) (.fork (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 25570050112) (.fork (leaf 26106921024) (leaf 26912227392)))) (.fork (.fork (leaf 28522840128) (leaf 28925493312)) (.fork (leaf 29328146496) (.fork (leaf 30133452864) (leaf 32280936512))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 2236483) (leaf 2236611))) (.fork (.fork (leaf 2302019) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2547907) (leaf 2629699))))) (.fork (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2728003) (.fork (leaf 2744387) (leaf 3285187)))) (.fork (.fork (leaf 3481795) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3793091) (leaf 3940419)))))) (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4137155) (leaf 4186307))) (.fork (.fork (leaf 18322407502) (leaf 18859278414)) (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 22080503886))))) (.fork (.fork (.fork (leaf 26912342094) (leaf 28925608014)) (.fork (leaf 30133567566) (.fork (leaf 33354793038) (leaf 34294317134)))) (.fork (.fork (leaf 18322456660) (leaf 19933069396)) (.fork (leaf 20335722580) (.fork (leaf 21543682132) (leaf 26912391252))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28925657172) (leaf 30133616724)) (.fork (leaf 34294366292) (leaf 18322473046))) (.fork (.fork (leaf 19933085782) (leaf 20335738966)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 22349004886))))) (.fork (.fork (.fork (leaf 26912407638) (leaf 28925673558)) (.fork (leaf 30133633110) (.fork (leaf 32281116758) (leaf 33354858582)))) (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 19933298800) (.fork (leaf 20201734256) (leaf 20738605168)))))) (.fork (.fork (.fork (.fork (leaf 21543911536) (leaf 22080782448)) (.fork (leaf 22349217904) (leaf 22886088816))) (.fork (.fork (leaf 23020306544) (leaf 26912620656)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29328539760))))) (.fork (.fork (.fork (leaf 30133846128) (leaf 31073370224)) (.fork (leaf 31476023408) (.fork (leaf 31610241136) (leaf 32281329776)))) (.fork (.fork (leaf 33891942512) (leaf 34294595696)) (.fork (leaf 46843117578) (.fork (leaf 8176315) (leaf 46977351692)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69532967613) (leaf 8782861)) (.fork (leaf 47245819920) (leaf 74499629761))) (.fork (.fork (leaf 47380054034) (leaf 77050077891)) (.fork (leaf 9700477) (.fork (leaf 9995425) (leaf 10290373))))) (.fork (.fork (.fork (leaf 10585321) (leaf 10880269)) (.fork (leaf 11175217) (.fork (leaf 11470165) (leaf 48453926946)))) (.fork (.fork (leaf 96514024147) (leaf 48588161060)) (.fork (leaf 99064472277) (.fork (leaf 12387781) (leaf 12682729)))))) (.fork (.fork (.fork (.fork (leaf 48990863402) (leaf 106447348443)) (.fork (leaf 13289011) (leaf 13583959))) (.fork (.fork (leaf 13878907) (leaf 14173855)) (.fork (leaf 14468803) (.fork (leaf 14763751) (leaf 15058699))))) (.fork (.fork (.fork (leaf 50064736314) (leaf 125911294699)) (.fork (leaf 50198970428) (.fork (leaf 128461742829) (leaf 15976315)))) (.fork (.fork (leaf 16271263) (leaf 50601672770)) (.fork (leaf 135844618995) (.fork (leaf 16877545) (leaf 17172493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17467441) (leaf 17762389)) (.fork (leaf 18057337) (leaf 18352285))) (.fork (.fork (leaf 18647233) (leaf 18942181)) (.fork (leaf 19237129) (.fork (leaf 19532077) (leaf 19827025))))) (.fork (.fork (.fork (leaf 52212482138) (leaf 164973421323)) (.fork (leaf 52346716252) (.fork (leaf 167523869453) (leaf 20744641)))) (.fork (.fork (leaf 21039589) (leaf 21334537)) (.fork (leaf 52883652708) (.fork (leaf 177322959637) (leaf 21940819)))))) (.fork (.fork (.fork (.fork (leaf 53152120936) (leaf 182289621785)) (.fork (leaf 53286355050) (leaf 184840069915))) (.fork (.fork (leaf 22858435) (leaf 53554823278)) (.fork (leaf 189806732063) (.fork (leaf 23464717) (leaf 53823291506))))) (.fork (.fork (.fork (leaf 194773394211) (leaf 24070999)) (.fork (leaf 54091759734) (.fork (leaf 199740056359) (leaf 24677281)))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348550,513829190448619188720341001,329669314667782341886561420658827857930,26611551472501694385986224773140504,2535586541190792238241093783584,186104251986539797038821883895200616526,43974660955555465882030788471492693,4476666847251496850742612987999,788958253210,204715715923834479875035254791665914013,26611551468874179003327384360587422,180786690887054981592196098807461843108,22717804197570936019325552790081708,2795589178279578608743152335584827031729545696354209435824,43567507215594198805125342282715314,42512821916204311943080085215842483,180786690887057399296261342489443831989,206045106109574001498458168018311352504,32886730854116157514563312765433374896712696565948,4496476306026850073976747790525,25151990491887668129870123727786175,329669314529127012267222960764056244416,22717804196366732980586534314741956,22068687851214777970012097658523857,230707052395235695695362812459315438093430742001342057296336972365068077469924,334986226591506927531424742891830644965,180781498580256658232740009300354928871,43567269502090665129625028923592937,1481004571746774251303190768474697601945835,18905008394421788279857775110263024,186104251986542214742670987781759832306,196739373710084838569004015051107209459,3169205089899514502266808701172,139864740085,145237709046,110339657976,281815159004971260743622292214492958970,24989711405599679413259709092335868,147387617533,149531234560,129667010817,139865002242,146311647491,146312696068,139864215813,159516447083345077272912675471578501384,3288099320137791868688260272393,3288099321908733349556975440138,3268289863133344097525284802829,28337441763843861025039,1393966071032206892330924618769496099524881,2341300881777161219535163002824500014649618,230707052395235695695362812456392167193489675817079317632625155897378935509269,212692057929625910616795628322530791703,2700651025758472944737219356782598322393374,3169281252668872079474821173535,28162482004878765542611171447426431387090448945735843391525847831298871625,28162482004877358417438569932251993482037930248074933689513562753241354584,220668398984603230484223859161219600730,1889952173221770801034053929552602931164916199187428310246720773743761944830120286,289791906223162394432705172794662064479,25962752094399687139706233443357027,19229546761166655046053559698624890,745377902106733889014384880524416897003580277132792229,947461101360763281642352238234189933482414,196739374185455023761037313553412002224,24016036828635119678110564402598322,1355805923922294768842205877917144342499791,51227256296516585257668425383971950697909087871648114970890706,329669314608361220000863099292069925331,26861107630853814260180,15482488201218967462134409627557069371496591263848564937819477620786997521648297218553,3169205088866370713557492830714,99638005887567581945651624325255727629077249386391913238630911]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 21812657265193085125317687928824336185934351599602016052393067352510010772834463124695564953137168086823837877582969067507946603037819655974579505003835027685375155497898970041558726513885812716830713417024019215354856820218475695436259003567691259986155207239924271645117611772523794309095718186892360300609938456185536704639539145828993864999087539124123604264632696720918297180823515989207229692859798481547357545220246959622759708513046242003506210972244080100118887819084947570458747415281791040188404847093901825551612750245072060712482316274037710024770495081588839054152431442851954735000563482300620322875309355442068085459224483334449498604796168514055998199839041469747946080958621603074893924523652189558046037038817802539280436973759781255361808794194803981455685068481022366998071142608514372698111261324870626100837870516530230666827959144591103543900358413781276166677368455290400344137779280825167327216861456375751251493641056909461857043026400661985714999018232496767068717125258637856319255875261644096643391879249096153871546545257533929722236737455591006891762476664947257822698016979173586694202173974167905448961760371444886136340031877390332204048642583003917271413392617630501965769854454571598612475723972668632206405945194576614353724444781074229455550546406525429607237188509963589792431216280434661938497722966487023230989665562884309437847724525542824964294688486851001631038401834154653941984690162662076059312924488233465432857959925539377259882437963526548761956035203450074121615658563151334009716650958230022949111683464782593057025390309010729607217654333657431243568683914173153642662826144061544807787409861322756125661491111791847672581474326058348485787883828162555936705770484367205957796710993269138065926656284519959922362541941816206943828549677114005340673091788107869874830168249109180711591540634294102172507237102362073312255015277149259241120320018264135884467809922270322854174854600980021941599001667803940771869411600021507046472483670037897557237234240262361547469441971024527360882116771117772030288566580688113311548827388489381981974952037219848075100638977631630071564280519140768545105970295764608452574503643594883977946416856193534117476548230958143826612249267712107924179958888131427852363653745983769928798311407481736040055926870306070657090544915282180635957540298957765140363055745488101438601387373328742065922562954085293528459400590916786553156362239995277972962729886349392556313357184960949807990747080817277581428808559498365724559997949562097264166292931818304358638484118711373505532985933396606940058481145202990848643351823526911525052069266488649352816782899084162847847690038496180479104242476322295479989717751473865503804105270545159213753912961598109261259483574140392495187746762043536727824067778574414646583246926741591754598984903126016605414998244207595850365954975209220721726308079157814303251698104526075818629399792751182994619172843801590605098124831528127979067636508560698416815181373488565885942516561825893451382088448413204535220178776797994142204491518751060644778812055571444198492099718923953218398636317472760609479115804670)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43162096766047774152942870219264666,43242750948432238402841872903017126,180786690857339584946068513693184037543,33207904783999414309625,329669314608361220000863092695000158970,4199373111202938668743448072955,34401432955729768821830085427598077,204715715329584574506237204186199102211,22068687928586473165191941049422596,285803329829594543882776625237187826437,2911758290802637286683556647686,2341300877963929563555027474510490168103687,289791500535351403257753963260164870921,571202995511803371749347236760392448356486259229962174818795527005286390295875470944779627914259563909899,4679294939232693221370652563541134936936335443839573937105692046628862976788955239047793425222677155318698764,40242836246231324739646833957540621,148459852558,571202995011144737587866688956733477995917771515615313073251234876285174845303691628112131698068402836240,40891863459700451058728490971697938,334986145461866095073265998020944335635,2341300881777161219535163002771723456516884,4536095224758220198756466627349,22068687848796335998934887491474199,41657524977320113908159717963498964063937754141467,285803329997958016003047179914728379164,827662427258572401453511522205702636180254,42594189297145527381072347183256352,35374632025900666463176820036080418,24015016763624158979734246875468581,4575714140242945341170752361254,329669314529129430118844100839923421992,220046931581717402281055017,2269384910179976744362899518910665534026702397317312026875723082769865731524152270734296716074,44542568424457712653901311507501868,19310735824332138836455026089268014,220668399459952862018772237913366631218,220668399459952862018772237907192353588,24649501522287159358091706996752957711519110792090563095125766259532164355178279047989,220668399459952862018772224714126824247,24016036850396227171037260188619577,204715715923870748239973569215937516347,40242826342711010456606833787802429,2236792334558624966982604387896115483449878903018657046865544835580195630727938883435362358080,69726928101946378007330127432819363824553906096472721591758272859382056004152479505442011907119747907,26611551472501694331934218119287620,3941850149484205748954369037125,24502874109260193320881697697502023,1723459268522334473242956074416952186864908867814841111705237442342891543187578033477146219339,571202995111277281521827312231839839080168123554872983724935346000700574777095060025249165888257389597516,220668398984582678007402633110841856847,220668398984575424452448907742681633616,200734117808355358642840545602935657298,329669314667782341886543331485206188884,26936099741556029352577140663915352,180786690887057403723516010550748517209,2220496046747949078295107146920713119512832382873817423254843168796127425719002422932106482523,4199373112531194322840518398814,346857444197,375853192038,415586489192,3646396388184937,464447705962,493442274155,34483602951998116716,533175571309,572371932015,591701644144,611031356273,630361068402,649690780531,699087754101,42837340469862738669863241236419456,43486615319706200879726026239841154,2232718262605955994812717821051169388479141193235813040758660011492253713517582443169206866823,2249014550416631883502865386558444413767552940385140530763749135087088763915689136818674045832,45110475893359959425771834543510410,45434994447018386152554990564086667,6383830549861260,52284005576271795085,50950777357775344526,3329777062053555943322686352,138791064465,138791326610,138792375187,138790278037,138791850902,138791981975,138792244120,138793423769,41944676733798531495709248820712346,41944914447302065171209562179834779,139865789341,42269195287456958222492404841288606,145237447583,145239020448,145240331169,145236661154,145236923299,145238758308,2204199758937273189602309256881565432873055408720002066855366588390525529931725496136428000165,2204199758937273189604959581413438094224420635724489933249754045201292375320895729282639303590,44218049870799285927118155486925737,152889137202164522095531,3017836126260981110517076909,48248287725180031918,140937827249,140938351538,140939400115,140940448692,42593713841115384949275560861864885,142011306934,142012093367,42918232394773811676058716882441144,143085310905,143086883770,143085048763,143084983229,143085179838,143086949311,143087014848,43242988661935772078342186262139841,144159773634,144159052739,144159970244,144159904709,144158790598,144159577033,147385390026,147386438603,147384996812,147385914317,148457952207,148461097936,148458738641,148458935250,148459656147,148457690068,2253088622369300855672751953403390508738290650167984536870633959175030681126045577084829537237,44866710550035289767768710353130454,149533463511,149531694040,149533987801,149534315482,149531890652,150606156765,150607008734,150606615519,150605435872,150606222305,150606418914,150605370339,2285681197990652633053047084417940559315114144466639516880812206364700781922258964383763895268,2285681197990652633055697408949813220666479371471127383275199663175467627311429197529975198693,19998262771296244710,8775266421358906024171775101243962843397006452944319317426335359047129758963962855,217844393784612008104936,37114030440820315113,42269848960903835281478738002482154,42594367514562262008261894023058411,43243404621879115461828206064210924,127616597381139409817474135336864093165,41945350216704183943947613135672302,42594387324021037397513925176824815,43567942984996317577863393238553584,127616759660223279954587549687678735345,42513475589652959781402306807206898,42270086674409139736314939791774707,43568180698501621996670798545753076,42269611266746657269405941041075189,120968510211652629891471774231115994102,44217594224227918884573400583508983,44542112777886345611356556604085240,45191149885203199064922868645237753,130277650313516863535089566612413617146,130277974990531682693623483478663369723,130279922101853633253984182421229278204,44217990394058842542234905365320701,156864157617871972998593020418441286654,45435034065935641765066899723588607]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 84380649802227383392820197236327534695806327210514990302853970164026829237255748016570370235660069882339055082060844510906841279824110803722844334462803361532372458851466573736718686836717119681896673321364456663343978147050465512303163049957896672776609746645816696124822633067382299207863435158695668366928816123438971200276633017839571092824637309144753162268309838276589735339553874074947533386833196579335360012961010824541331021638437523837206489373443831331755623681585758745309437615429388516584422357999247653604832999931483442391474348967869256695311416750976011667509702990890008777413471413071996045227467906331023184122722517333430163795882977332696979137603419836425912239376059419403884240876142042688931776381356019358786651493590509067320346564868502427526768567079316745252317235041401707660446566578357669144621848832113134698377145780622520503616809454660802906999130959844638001429817995256650761373853093659792762238235050663523689690113090592613356513982685260964442775479203526477777806909681509697516962187622245426471145280969795290665155919397152279782622415924550990460191261955172966924937317006114553517720813803897062467142927477053850275313672012256548162924839474334024699214480758901121591790926043113031470493253053384166760151069914490500242913109098335533675158301379091431832119857374712215193013242205653691161528904996223066170315045457572505983975334237625271296772867924078638961182488208456635379936401990565085228883961295978506001363869748471236243048052234084227820260107700379295715315552053823245160996527102332430294351950194043362993170614256519153643684153938404538786485133759522817140504376775075365928665947749750426176139111053343955605465523559556915444347017042051751123581037346101243334765920945622173305766496538024880795309081049749073508757223411320649647393208799540771007916621697909515472927471380257389120243045635582746957681168550878922714313773251948912417742776254312529888740260824896920220284757234365341483369145435491677890340315399614534050731968369716478480183215572585767030145028503981574178086458317562130326005771647331107058175100911559603439966067852326549891278633844526759256140735884015333271306637018797015536916967165347785583679506982555142376832700062723711163689920979815506356800022465583934111492903324502729206962321689386894058528277415706845150595391013623961330592834581358600527176993213218610117328426009559368616469124266338165251908472262237005903269149877739558371643296343153338870446016271691885513994529797158935036643662885514918656401637597174395126002190274859874072258807787338093629609095120424695945734251163170094642540772983172077436017904068745576665087197153044051355746556501138601149176209688376436574108863543077610941314291125035915550951570242862232838588330258920970916974651539270608985990455101587298131824213930383288038127965364477460003244075199795398889136489504496338746316334619280846983811889773916939040121224162208718284232622918568493869714072408112889345558139474896885635728481777837094973845999982967622286120539878145926195696260105588931664513915569776159083364495510437398304945697346443669568705287303827000708271830861283823035712502891907699344328186267883849652361916677087343937651706931845201981138829717323056098310742533487698201930221449153720587943392342593007792417908193036346310895099048901163857597320831432602218787041461738348820979410157012559037024647826278987721123565835459537039678069070875900584814485589006081614959995535160445717107903035342944551420530280709538826639527179383163175241784893918456906594877712909284272121642192779281369274037620083328576419069882522129644174469203777394332794339234841694287661870453040332603289243975714373372121279924891540466806292533)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [163514354633383332758041955345071870976,1784581263813488405508068353,29871279061379388418,2314155410628328609527174148,34401264526974030852492955592594437,25963197756440607443559670334100486,26936753373896771997326899487872007,36672854840490146402280107889759240,2931508511770125558515583161353,2931520601028285667213412930570,37159692081219339868212979138925579,26936753373896771997313700248065036,32291636424574613711617968346076174,3763492480381300689683561190416,216680227991626147812073671582868935698,3941850147122770305940413682707,3307908778618033211142551573524,2753282622960706511864854680597,3704068939906147500674024936470,2733473164185317259833700914199,2931567749578026538715247285272,2931509719957967308410813944857,3882421770796710636236935664666,3248480404358026903089242706971,3248480404358026903088705836060,3347527697054273456135469601821,5051104882929962842485103203358,3565412400770423373424913290271,4575714142308998702820923479072,3288099321908733349558586053665,3288099321908679299764377228322,4753999269073820613670764811299,4575714142308998702820921644068,4575714142308998702819847902245,4199315081582879438439014732838,4199373110022220940639400629287,4199373111202938668743985861672,4714380351523042100809141457962,2733473164185317266431576445996,4437086614293820249297305211949,3803107770711898492090389107758,3307908780684086572791647114288,3307908780684086572792722691121,2674006099871630507778622297138,2931567749577900431328611144755,2931567749578026538715784156213,3248480404358026903089244673079,3248461060364195340917863093304,3248480403177309174984658392121,3248480404357900795702069695546,4496476307207441694694159094843,24014927634359034497631122274653245,34401432955729768767786889899152446,2931530272877618485211369182271,26936277996459205673996728802874433,26936278003712760627722096963097666,40891863459700451058748290502497347,26611551472501989533895802172478532,26611551472501989515868194491077701,354244615838900883189965544579389297735,24015403025096113002293316307948618,34238985495089327314007140776121419,26936753373896771997313699174061136,2341300881777022569041541946560336660698193,81323718504469635183039636482066637050067841265299364353112328240941123750660033179972240495324696944879691994197,2232718262727535837648496365175992956442190086055927787159056466567978571821525918144157291607,2814898823222011153470953464510555282019416,372203474579307724337596985681841820762,3288214172222996153545508918363,3479275619725248328983523385117586881175983197,12163171762660447947238513916862617852124649401321390511200,38944762012252295673273344550507631,2874788520043643710325391624171279861748848,329669314529127012119036443856387708021,25962752094399687247816819930993782,297767842768886324380384625457659942007,2700651025758472939899007879572004011414648,69726928114169590029519935575065266265050518497683513259776121772285242545553829283174620423736366202,1807694918770379624425913676403160939730051,25962752094399687139712835882325124,41378641290188386404907991969535110,26773880095735248403402004212552839,69726928114169590029519935575175761606465835394881956021110271728601144381969611819488423570342777992,41378651200962255605644569186604172,41378651200962698327502338215842957,26936109645077081523396694264648846,26611383109028836191610010159289489,334986226650931676194744017943636219027,18724300373939426369970561715551780580642330704001884722985830311576501867570145402565425019065493,1870125858818417471456934488514300075811979819163276388145427011507173842159708509468562134167,204715715834672574343773432228915319960,12358966026938541789860325809543446170778965261523203789978,3169357414995507803311850919069,116933333969600480352114218839570596634801348809888,204715715923870747649659740058528388257,34238985495089327422093531833013411,18457301994449312609671184002280586566316992638707303126742450110598724401847565333812554758198437,34401264526974473646414915732411558,30830530399282434370021246505751719,24014927625896553688260121381278891,265862476172013705378482625205320029356,751327671079381300143742187551609514912241527158019245,36348613619248819002193903611188399,34401264547527393225536329593558192,180786690887019922300633359198328100018,24014927634359181999515117696554164,36348613619248819020208301852234933,153389468663311780822798841574021096331132342746109020339651756492367517344475947430333688990247523510,41378651200962255605622576806565047,2931567749430452586125570872508,2373973971095984761285114265297955621311677,24015403004543931401038843735184574,2901980534962489597410538748409165874566339,10544766676478624438165159962418319496776630366195948197060,2700651025271695116664775025046064295482566,4199393671353677495840956224712,36348613619257083251618719209002206,2931530272730134617810258924771,334986226591506925170187438473491518833,107672989922924603427946649144337168615704443799778809363174772,2700651024622628291530767023158802714629506,2931567750906282192812317611396,3248480404210543035688134415749,24015403015424558925480083706877319,180786690857339584945564070951157765512,4199373110022220940639396468105,22068687851214777970012093631698314,1889952173221770801034053929552602930451259685727223959625083533700849308159546850,329669314667782341886561350289278375395,25962128096456822748526503732975076,25962128096456232452716146101065189,1484762178059136712309389044516303180361157172960597481,3049094187148236516265884678856758157972970,26611393006504373730557868005103083,38944762012252443247225932884710892,3248480404358008888690196354542,2814859607345103689718300023759741516879343,88324216304,397739251164516792961963507,2814859607507293618933214021940750292456948,1030085803425866628615685379575,11683460271360928952060639893886458,2204272368494202472818708945211424037323876382556165130914557538730864639170502383310412551675,41378651200962255605622572242146812,137187071485,354245183993966258135752028319805183487]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 383208421677997163700272218866167917871751453915561455940893115927763394762608229620317813112267738002754328723137185468608195354186776451526464395310703438637448524824028047266251068950073693190491851850020324950298949941197172970603838429512229010009161528060177744557313641014658721295260836681245695514308067024254496654005970024168289990368574101358690869814909838939219648341479119246873636790554750012847678904212522442959619654840963493316832803600960932971382663220930186637579725310091693237870214761458500462221539479930077611048956428103448697837994572597150818131221806280188650356223208430187242225511276181630017834909611735584618633136900151669898064347995296044054091269138362249097371107443299850370368504321358980520207929031651741393624633753746584288506183369974523237232147814659412453356165041453750232766535551910487796939691635840237008252700674902338550753936112958304468158643839795316802619570966700963240641277341642908093660711304346161411310083797269089261763484115779045556584069013972687908711621178017028856093439888445117427679466833235335245402600856517067855313416950183117598499905834654229590748239720933877248517719400657147449006632305898501809520991574177532892881475479465960865205517747285069026090369844271432703296503634555316495410501945236658318832007449087670997525674253279293219198049593719931284009889277238909638144510775782553394518763154885980758793694085313630147209015886881961041847094694813055411906514941505744323823886413302813318004343266226617518427009422546714261444983871547838911615084915015484935884579847090355127475805099793012968837927160242093286539688916573264273313375044319221476787530729140605047716412012852225341873841107463275565316942135396606768922318255515507460084637328202821752506874241760969157226357534679121918660377305060137444387374229544332347801459739554781895886279863261715601702394598871910158698203752111584110651897818304861161163780794837296859458349146986007507945022677115338427009231002259165621224940022896191253512101047996058651910542599505689396286129353435774802173371974748672600191251354647360135660460641737939016729985707617502189914957240343685488861130114980366062262143545622601751285530590207297869636382776436739448476890386812336363649960482799713713254885704466583613781087699950506551014153742549618802471977049192197752389186520585352897277311950532392300428842277564133210189100915034027763516506336700257259392488603421674814522777340302196784598956375032931201296950340186981787405371186288451257768519052418541820126628758562197816981746127418134982597600862619979672812985809441961887378057326444356063780109575766456946742972322768219324297601116299298599413948955930020872989243788435287151914937909907244992852893909662315200946416791966759015164275400761428575865257504204544858689982521605972027617504744043367198365424514651314282372878094206164635498525149331057296089912142583766619100519426948595952798723614514056382166819260630155897773307532724522822750889194577153154746505069793586163888592677206741818642535253437925548445591572292711394149591898523182051440514901900737164534982473631740703139372128581972767959558828637194846563090504600621201261893320274855251482744186460498110042177415723256642089079517697813911617985753050629357113783278357141386304907186817645261702296510825962597874208436664637464143810789752061574041363182899593802010854791935945976785584747615791863250116909583194140001621365136972291481206016300807595353493574607650588853830)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [26449272401930184010181749831210496,289791500574969112473386972039515608578,79197345283,1742442458415038590909604812374814252602893,269408099157023010857464874322448136472502234062624274,362234832558000212017263669949102102036,312388539099351519781270118753117083157,25962128096455789640779783964759575,285803329829580036330057194135986017817,4437085413632196007489959269914,200727545634048443732645679314963469860,41378651200962255659665772335011365,181245383063859461870383145730450198027520330602024,334986226591506925170187458264700818985,24015403000916416018380011912566319,26611551471292030570492455897830961,3169205089899388377286107469363,180786690857339584946068513695331817012,2700651025758472939898859693068292361459255,24014917728420868575359661779752504,76562286955308486979125764378802878687040073002500077008349445598229420771470018236694546794575664703,24016086405474498940258565040117313,372203474579310141894088338353777874499,30830530399283615249872344632399428,2700651024622568841397317967286723029669445,26936109645077081469344695127152201,27098388727737259745465289083917900,24014917718748576448615305640973904,24014927625896258540359344638301780,329669314667782341886993695853505943126,24015095995414188626730668753360471,25963197680277837977869680838186585,329669314529129430709572300759698511453,269408099157033899893044085076450046244453651451057760,76562286955308486979125764378802878687040073002500077008349445598229339641831603629976822208551556707,26611551472501694331934220267066980,3288119872614595078127415236201,24989711416483701102559725712348779,24015403004542750683297541253535341,627198254737887125332998261791153182204232278036480630852399104377388757116070024577445636175601808283250,354245183993957794326849152608494524020,180789044280397931634582743388680099446,76562286955308486979125764378802878687040073002500077008304844107832278474792411481346716996303165049,41378651200962255605622568215615098,24014917721167018437698118224189051,206045106109574001941288112178397484668,348267877318712142683245419468543039104,571203542558091852273659998187327096719112380715743787157251445035603420871515263004404792772245967705738,34401432944848993723449451261204107,4199393661761154389335370634896,354245183993957793293813470082250151570,2285681197990652633055697476349680290571838046198544408187131505211450886311279523496005310100,41468604950067456087709,25962128092829455029901055595910815,4199393671353677495840957208227,24015403004542750683273349849847460,36030374948894873928684692470344445905805543712965879705092635743357000168520086021097295572509518178192353151977104590608040,9345982294349180539444063034521835777226571411437997681666948379765380083461479635906974592374445,196739779833645886687998519554443843247,76562286955308486979125764378802878687040073002500077008304887666635160699793743413049083469305583280,2931567749135250637747737106097,180789044280474099126541025832138446514,204715715834672573900997489475398571699,37971087502988172222401559665481396,22068687851210498055109441380161207,181245383063859461870531700954049100557894309811896,285803330275256584802972368088396666553,311059554472671179879322269063951554234,24015403025095965428340726094665405,22124778550444591446594294754788921208657581758,4679294935131297690329253543122220572950098477346968772885007336664385834933258335639347597800064969124976320,334986226650931673685770576366206195393,2901971893439053865579837921443282954589891,329669314529122176121204561909292472006,2700651024622628290324645054591385770301128,334986226591490001536878406972133349068,40891873363221060489669272447751887,24014927624687332720740317417150161,38944762012252295673268945161787090,285803329681024809187524107456795088595,81320617685381837971404919882460017192468240643602499580054306671078415453702494973741822231229687246935965144789,40242836246230291289558373325346520,34888101768912445249696905691371225,329669314529127012267511116365095769819,2896650335486922270927977336381814061733596,2700651025758472944737219338763801766401757,5051103672675887553964964517600,329669233399483760924209034749625669346,65041908008317137881781279712488734027491754710756,40242766921589419978316412020594408,26611551471292030678585444024489705,196734181581598239523011006544671971053,354244615838900884223001227105633670894,334986226650931677965631449019753174774,281816538129596146542946794053580527351,351586728002387962581041538487933835003,334986226591506929155026502343768938236,25962128094038380849515685307487997,25962128094038233131441306458691327,42269383506330724808859309045880578,665273915354909796912474780560816734932300251489469672945698829890792424073473448774587327701271328167693,42269383506330724898931301593290510,186104251986504738041974677508349728540,343610791803286033674377261040223229726,76562286955308486979125764378802878687040073002500077008215641127038155982226268608256123550279243552,359086538053597608091555621,484814970777868088527394599,1426203646406363384273394833192,32291636405231357677767748917237545,23853123972658047252902510973785898,21905457970150020451226353882208043,36835133924361464071286379633547052,24016086405474351366305971874010927,76562286955308486979125764378802878687040073002500077008349445598229420771470018236694551195306530609,76562286955308486979125764378802878687040073002500077008349445598229420771470018236658517997556700978,76562286955308486979125764378802878687040073002500077007858807414490933603348415732856980036055570227,76562286955308486979125764378802878687040073002500077008349445598229177382554774416649459427560232756,5199432795414176724581936764726,5546268806876909395149768038199,5159845313771883211573554452280,5397655544949697129464526444345,5516497788721093635854842369850,5318304056947199025596928038715,5318275039185573230972252690236,5120204632899912386988392814398,5437269626206829298261298419519,5159816296010221388152397010752,5278658539781617894542712936257,40891863459698680045194426265114434,5051103673118555368540612794180,24015403015424558907461287150884677,36348613619248818894087720539559750,2931508511032147689380639905607,25962752094399687139728229582411592,24015403025097441167866622859056969,40242826342711010330503845198174026,197398795728060430382278419822793561931,15577564092362419610404890259658572,19960248368332926362065668374271821,15903073118961387047561460385584974,15903033485536726505748238111872847,15903310803448929840574241018222416,15577583899403343360427663064012625,8511587904561717532900382760641572461726762009338118547693675537592717614415545809693434976507730,180786690887050145741343654714395563859,76562286955308486979125764378802878687040073002500077008215641127038237111864683214937819339284387668,265862476172011286936547585587996530517,14274088619335996136739946431877354068587583318,1676260544721728072397509576487847205041532556463740759,13471261792859105785240637401434445707944925016,9927211731502641013554643125252275030525846046190342482008847418299862896931300696332168740312881651492427609,1287202963437332084736957993318950218541094544068843356,394064557892640962432230870049783475844570866251931807565962940953366237969780935100769175731645620448142443703015261,48552154674371923908447,3149775534307395751214616394522633432833868522148081461005521328871860262485989216,43829788191502278694753,330041766593454182076880738,27422946905149825990960749471700835,26773830569670458164952863059580773,10073995642926005590299725077143785010460363478649767318797632053738270327133629654614120972077019040657282920,984800728847886252752229897879882612347094704056276841,1604372926958157698836743419768482128931013011853154154,707647313808942886758588106803519180170626963419207819733783549803,38944762012252738467190892680222572,26611363294734209913816903898601327,137186809712,81210194745472387318417331611427824088415558043148153435620403665659387254970399008609534332373145469,180781498560450826529993539531680520062,108524213413721982187621044777635611778373124200326,137184647057,81210194745472387318676714034275903048323869499973693499220018259094240285975735111796702493139900312,26773880087272767395863820668868505,329669314529129429675545782333893777307,388070205934956382462777246,25962128096456084878763556424652703,29207858387111308239065901912299424,43242770778445114142980012639426465,329669314529127011234061102679575762851,2703749302401941072917420939173,1269252068551100783196499670836183197638786271361996710,36835133924360283479665671080613799,5138008102812771330727921760593126868617070821674849327942849809126976845998551247671470635471001648210483112,37159692092101738279995128829876137,4714380351523042100796253968298,36672854840489556052283616873846699,44866235179851278362115325508884396,32291636424575941931260861657225133,329668746621658110020739245842059761582,329669314667792014031492556575431202736,279013818114093338996056812615943996663387498845595690154405970943178599151919225169352626,2700651025758552178941706838402279394416563,12176773166748799625150492976980727700895406006,34401264526974473574346326309705656,180791964947377231140621025841147811769,329669233399488596627505512079257245626,3288119873500074831258585700284,9809162813379557668365207738423880430771185112591521814461,24015403004543193477223899436586943,2700650360008570969491268022784478535915457,960911027232220818239393647272359377425656651473590215,343610791872621556206735088097146542025,1287202231928277182200142455520274339261030427176409036,2814859607345034342104000622520375800076237,850780496270947030184113091622970377538553910440664842034571483087,1595404420867097256681728889255074673556724579534215123,89399793620,89397958613,81323718504469635183039636482066637050067841238332834663396125960236566573181206935096968721198911415956604557270,343611846874858987872655140025574594521,2373976629551976331116860018831492963243994,329669314667782341887047864394165262299,265863855068840694855697824928510777308,5138008102812771330727921760593126868617070821674849327942849809127025846659387862810209361414471822832932829,334986226650931673685770582966497187806,9171381261204932511828412091348095080017296630266249025504,26611551472501989533882590584608737,329669314667782341738987399898625218530,627198254737887125332998261791153182204232278036480630852033282931362690041756604142342247051604772624356,10294171510061052455412374468500607131691487649816398523231162111564359565292390080899867448549231220242880485,571203542558104073992073122145932408064204177607432078659940269113720709553420035580144285696037857892328,22554891267849388579619525609232361,329668746621656901094343174866144335850,1617090934604280949211939098245918508554223,12177148849113675749581782675576498405100328946,99750921460081060517222040804500135876828135004155,26936277996459205673996728803039228,9345982294349180539444063034521835777226571411437997681683281933377614840266598250690262587250685,42269215117469833962630544577697790,301058098604288299313403903]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 367537569128533445051453913830137562613112030450080342864678128854718366967414273239683307079852218799938549866676461849773778316802553263353986923677491716747466811468414104479364390878832151748576792830571813656872547842803651897273601517505759854481038187509938133651925806124183107583959782455839722503765184438677419496489055244131397399963307778097239938078549660994866017078923426592924032309574410641456526518794468573224741061180913601343413552621472694095653423387947057198946511497296490220526843481158649966347013083251472770087163274181632808522024692470304223754607027362785208421615062273409018932894203812062705464602819642864258408736957916026770979186209108823824478488670494406991188709316335852076428177601368524697045049463740186089511923796487405224163399955497036800023832445632878399589777497525593312685473217011404735247877493815299011595091120692742293149109765157682499007850449084469152911772474539197627580548210636330636725732492298221328656428600279752416716549379141706210002206978213963481429575855296254818803935117978565095367670239526351230778537253990937448527850046778867763132516051436035286406750062045457603195895330608618873789814100996500226273526534580884928660893878423354344807202007199005318377498838257442464254055314884846490363273004116644215404440696858448142459175635273259229580551533611927687068457625835903044469760800312419431855281070204499573605559872116999598017672748760525889743525236968068951861566978978527882646768835512706601045607727801641629149037209038629728108245123871463698219365005339905816978783622820400226996625625793365195766467732334569265370165125188709460437583650160871812324966189904524642224290714156710621548134617798124269886894982003910173424939787423957248181395578994764951073579597532741794603113351489440221526468369884950786847313792675258922066154065235689009020646248119871338212584927979101305204392540179698400374177560988761484376615137480493801435674600510182515610740292930821829390603537860708513559630390170885209464872066185295090804944487692385795334891711566616373874485973201645531358794323237156523361628894012468001694804193112883737455572864083056556035798348456441346543341114701419179146952763682079888749980344974506871607341141452627706033161507454302349270358229002349233602328289399284782621180206271913909177731179244567631017502370188878945871394234482572861692236239383771462626224023248389437887182415692683610947673887359765233585703894512935831368852945483571726908609380894057779343830154125747895260408590398279316069246008854816815575845223867327438308303704406080049386654082100777187516374249985089630287324265545051920377651358927656003802653407086777872675082961307814002739839642270498489740436983449469271588297619785204568807619566905550054881253929918082421247640767473367284643835887693485663810334382845949661670466707890311180338244072366453360577582002743297458545546082238932314906246151700226602802807308088935766245141344258771341571793054685620911642837823454099472817433384648364672736112934735984948069346308301516574527549474495318817285455558250211619703280991113054916796057592300547385801801420985414449787796317000798834665574615162963308194930305782330567258579364865106946001805105804970868629486425489552766463246825876856409460108195980446076662820262349024972780483266080431041753470738094274203262357508605060483621302816995346470044668245930883743638689041955407804379867399780448368093350176491130344469461148933628731278373530245090375530414447404039868427042737591899900976384780296655089303950275315217011136390606656007939675909729284360786821351767316895585155265950391763824487883995307992613909175478101564157165688936320194669379625759617410543886609522886525584074945280580330453615647321284526402885157760602803597169797206690463522959648616769220150449003729380717757150124849532751158516132000072245284759741054455539496429329094706887827973140105760598631467824794203886964444905492554)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [301056916409315745814026240,26611551472500808888218682208196610,76562286955308486979125764378802878687040073002500077008349445598229420870520938153139793906437822468,73348740552325189605381,2204199759058853032440738125538261662187469528544604679650150500277017233624839204257589729287,9926833213547587594103906494865641319206241018732219863304251479687007139228509021298446366847650871248001033,665273915354909796912474780560816734932300251489469672944602346829081700392717497797459022927394127321098,1486468370563103889895195782924636499580940,38944762012252443229207136328718349,247185130983866993898112348734547462896959401499253850486953234966491925000407228008732687,329669314529127012709926804134576003088,81927092120364850576395484405024813095048301713317677467964559607132167280841413869991442881027611128567364163602,19472896056278242406129368826419221,2357306247030429951114795391000,2357312293725581489278889859099,40288013329350044784668,2941563158437869562961677031461,1256566527289870479856660029164530080655007228620574297363585575156526247754229101820624142486378213644334,112498021908509621698800235128068180631269600057280823090223153,2206991147198206369505637401433013694905766997897446004786,88325199923,11525384230023843872052219589949090487547455396440048801845,76562286955308486979125764378802878687040073002500077008215641127038237032620803927058656625539782713,69726994941173321810749511496151195609648258884095933418756300676329294371185311228093282029186160702,627198254737887125332998261791153182204232278036480630852033282931362024616422713457081846021387809036351,2297891166231496493352251136064,42269215117471162128203851665414209,4398239129503768790122643123821343494361028285274155237438065886640258809633799557677710592706079413423088737607456233541,32291636405231357677767749722544198,850780496270947030184693009000118460968403774504092543313112045641,3248480404210434936088977512523,329669233399488597660252964229349906508,289791500822561956476607513468725762125,86379590011954978911658495382900441047435224964587962167990351,232140616978426982589831248,47371563053654512605270,338973829469033928835085290077565065303,117293223019939310667490138593108784160215018870872,298432375498543073614266046162669148256,127620492198068284896796341233463498851,2700651025758472939902402098495965078394980,3008972353794819257579554076752068936884384778927693026180518817515266398077687909,571202995445025255885683680662797110344244047513086018416581863428808651884509531451618024898329036560488,285804709538530755002259443099572312169,338973910638288843731310175021873174636,319035490701483669729178021451203647597,1399406599919780902522646784234539331885168,47375869029320257706097,206045106109574001941161993796645066867,26123742508572972947576,3327632183375913427385221427495978059296491218594505367370128177908014829612931198,2703769857682865580741826779264,25111423198109535113332885581654124277511383157483258131880075,1529978646076055321957495859084146369468558,338973910638288843288642360448372381839,2902094853357657266989951594485163613296786,3268295909090913988742438033555,330047521977629370054973588,40242836246231619833434049112184983,3248457433439234608620227500184,40242826352383154955394987140323481,329669233399488596626911032522881636506,13247584645229734153762334567582472138498611355,40891804018024022179603245971544220,25962128094038233131441308874840221,1229689590383736831319385262090222016615251909830954534004369788525529336901897688772096504005976198846622,1486422505706640579242003248976725815695520,1481069051069654847481852208435033685629089,627198254737887125332998261791153182204232278036480630852398658340701397297288557471949258815509949946018,12176626154795051332668706152730938012759857315,141578684861917544822378289598755248292,138078746989083506565272781585428523851626131297775994592179579769763539971153298349033552862280521893,904041079178468957027499746278451503659484231619582120,3564774382133936995612694804793770894579988147189737242522937309956220919115520169,1617136797513395282441248437478981676144810,14674674404379469239460428492884139133164951723,14604483842678171126063670352779439,28337225423931683936433,204715715834671364975213941032007899314,220665883629064880959728941110247463092,37484418636612759533123763828103353,350926333013140101358080030046031255738,680633860837907818989672339316824378448061,142244596270373913730397472127357163713,140912934385429305659331146477365237955,2700650360008570969486398046258649544169668,1023782637246374174374468139226923248000974142375565512,341258444614200913996833975057638725687079334980982985,26936109643867417779956117622102219,140913745681813451726148126357649234125,8762912169371864912962428359252175,37484418632985982074279877377726672,8032388858218151860399957738625234,11419293812695958807772810829384171085278648534,37484279964356260222626800415054040,1069699889406013868998261840091,343615579006593158382684746884321712348,1486409877147907927196495103754901710280926,22068044119972070678404813124016352,197412426675927059110840112562265397473,2618982591947545738260058080837899010873571,169496529740660502482443517802074085604,39025891686938661836466681323133158,76562286955308486979125764378802878687040073002500077008349445598229420870520937415143930168489384168,24015393153007870083274670648596714,189559041042466292252363019111970910739498838348944058120428274502270609564190486291065424368493094313074220686591308681049118958,2466266728938290778435472234737,285804709201811064316636008327815829746,40891863459698680045194425459808500,1785944100680332035586742506786070125353224,3288099321908715335158465960210,8511587910032273133397179763831571332976837483856298847371820621112726690608914790301404739246355,21905626349338176376777806958401812,9345982294349180539444063034521835777226571411437997681677837415506869921332936189429189561129381,8511596062154764362619817643573558309716986613665241462046419163461488502465789216959403799976434,1406948907438273657235146921961159994494416381920614899,36429733326342539663833956932295158,27748455833808976500777612638624248,45434875596309772331040014178818553,8511587906551010478561242665143645253334520779304594370309079414264283181526202035987204578318842,180786690857339587454879779502661605884,2177964680067388825655868675977414116383230,36348613611995264138558120184289791]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3050182775675350426732388096018587163540758246907147903060859229895434466048740207506509740948453210162727971919817161927574332250182920862905423550417535207501334763257185705255441881941187829934733112489367167793700546801199376985152393553458161127083647612966418060586129563106630024644411547504240076484668411594894999293741106933956173489364198450624244658935748270294570722579719309424866506552512433048744865618983274179696473350890134010395320868922803597065201602767207092875067369936209618908285009422023998340215528368790084627629590716634849827461523598520501908740279066041432583457073213624986533761804182327578698707036903827216316328350612530317242157482045924196247397919652458155310607408285644866838263888837107970749331841369515524112273785342525160875186819537839174993961837806458884415542249026205898538034869864906103635133719380763680671179558252665846966476106183652884830317564533632795880061805572768532382006478062810699675732652011611962229429282921701033410544314347317536899152912385063987383076697882724311625468962923568011696483541968493827255656852039868266205929256596450662185020666174243250994786028017811825731588092365219283300592079095511101066773696572051453874287849018293479575858462034147926843275537719825548860044888551805785192305216593532080430841805654986798492503115366722739658386168238184155279432492389085806613306618794537909982084687978158257718560923092359045909672593579635829019848463400543989017000853445203345946924131876615849334228153178145833777058933074093643793751835599588844561038815634440026693803770552906333945084430679211819279295459908812586730951878060593546970959115077115536068431255876940859676445193391313985030395199592785635789061563810818311695134841705522888759931959652033907333092411127479123418711114449832008985247477896358319516557980705783448137455332282270925005137549611568452568840819489032913908029425294230228333519584934195492237496634195466660047942477410733017637930030519900440880416589402427000750175556935249765288134978781011581776068168501824462419488241472063891380169494505695473758553731155119471019370033988034958138316363507682906211719811190214614409846919168287130545119337940100122177537376986164875596908119119196541927143507559105150989775750484947854342479167567928662767645108760564001849293396776318291806500535110998837156688362711867318231741442892655510546318402769532416541126267328200265145596153498479164421118877020880050995523478656339778349915002542750419368161873972585541660347115452971739809398940699345248751019874098942573818391236274918474441946029455077047919253017292958899785685713000239851450850901531408984505745521910586009105012415410379311623152121739400808916865228354698046021030814079810209095495581881562832788098971114145384495762264063802254478836996419593228173062959418076244243662410360261303557816827270571600827155240194895999895585350808881794536406762219763406100217136148364505455015028270717596044296996436859735131297320283393018290249468069463180082308524052891658883425942679028115993534616010633233319392908091621270789730360695945766693284597724713950507162494914233283529045009424739813959524362434644935035441164966590048125537937222452047827310512400517252282193416466572547901598830640128888940852464558664918337278058369442129858534341582733937313424292487685879223845320969386711818226758199178091814003408475643083773300790272361333897399642139378582485)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [36348613611995264138558119378983424,3248480403915251002112605723137,3248459852176353591022632311299,2232718262727535849408851863877681647425094764031797162436202592322837185159769929773614209540,30830530399282434243902862874024454,278644593320595867425281739901218278747926050733860478624069801983688388483592,101244649692680533718027787256018990484492120471460200922094147,1039013191181097849941109957472593041543867174885549539569064707676767747644646088866625854020,38133366592903086007874649097706054,285804709439495551859429021114890132043,9345982294349180539444063034521835777226571411437997681683281933377585129705655401563665008269900,22068687851214777970012095779478094,3248480404210452950499029424772,40891873363221060489675868712213150,8511596062155553586717571556786785653925990418758223610547057931559551313099153096758724258798300,37971087498152026167936525294279389,555406624712464991541471901739480915221216,334986226650931677818183599426451020513,26936753373896624423361110571653859,26936753373896624423361109497649893,1108274403669319675188560219879228730822943374411215276346903144714801010216272687281698085607,627198254737887125332998261791153182204232278036480630852033282931368671567737636263770314183376034175720,76562286955308486979125764378802878687040073002500077008304844107832359624237865978688705438293269226,329669233478722805394613746869342837483,506646052782286946726517082553632365956100771325606827437520147064906837400302,22068687848796336359231651895089903,64285123870200660986260979801231115868085186025342485303433973,5336322093027528513132373645644283040649479379837362795275999094280357161495246939142306188936590320512893637589934906105,2177956700724081650559300210336273569159931,295158765720916699315298165811392764896246883022745255007439744798661068002832329844826238166562895199403383599313646581857753852,334986226591490001536878400371842358013,1119553376611930238258924976790311678721527968246209278,4679299420636021961164209112251635523105071419190866283237415451736453674802840417012066831887524564444486399,112498021908509621475820009055347863115289884623480265897679618,2461072961177627450983056458230886516038403,289791501060241607873256039778228804357,26611551471292030678585439728966406,23139531377254186065962282606441761564880229290642585219778842102327955269066221471077322310607067176888942954906165610388231,200727545634010967032489831789606673161,121319354978374359577964099074269142554329829448459,1807694919825183767268497808674214804626188,150108592576137262936240088233123754468592218980843620996061266004814102621370706845559165161058704141,61846441990025262051561823238542164794096663125356203369710350406073621263,285804709508816567281951479211538979600,285804709479109633116561196501484116754,2700651024622568861949056900735418999675667,24345959507876889190760541073811773901793424220999267774898784759107944347200070458133,354245508532341465924518042068999904022,43893491649858896056794197190449943,199442100288527476250710352478273136976307226425439157258352700206731148243097508657601305,10397712945570617615945725303490017591498085356463049513755,9913353850765672280080240675223123057667914800188983573684131306843276052455582170469864665357090,197408613454277369791457467646409612070,1508709613137665801482099936108461378678161753276816168,7549273833083974284176166074902309251786691528023677622115007177595698,197409261451415914644217227184676379448,180786690857339584503274565343962733369,51686370081478388410876398639530480073942852722820879454838177604808383388,9913353851761654352623507684466718641515608946099530014435708078666307756705906527991292424723370,354259625654010887994886139119634029483,218001829652820687655492902081750342575,896899620176666431362707861996946441581986797663126349316273740721,24097731134555342127403747580877750,665273915354909796913142639699618900968679542513666866948019208678669586484065192447570174393785604217816,1131152304994544757803965043462015511810555437213720187961369022385217285861680873268613169054852067728370,2201222118685337631352694629425034623650143448083688075182159966235478140842515455]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 61592492647879762588897443572748592525150701975502845783787882451111575356338895105055563555268262125727687229428512831841577634855253076844569374143875014955999196503342543857704493366782850898311889966512765272668577322707458865391979097969298130890542028976857811863497527021406618162929627299869392559035400516508676393514724378066326501304191307521741090051619720304606521036982239807804967010345940144283452039212642625211522816299920221619382434539800377535391024265286132659208023323047621630490446480585732724553518258470862964243885116085862068763432631479570748055528248272573656692367529484792263539476076268625119618902070886478424343380691057460973822795752986158521799436455034669643930448187128454519396614445874546270067905955486306027247364255746224789245530620423614481467811248737301420323134161916033991795781668826341388100211958613743121421240943270224520283054245160430010267393958253843073401125408954315051963228321728976250366700841593454348654336823404400540230519691191794917694450792705382010980939930368885206296697396131983003585168677842196580175899648903646216713085630560056516284060491837231903506832882845234395305530116555221811045493914571783099172894969263239811319165279127831020174628793181015871859991719510736563119976500401308520091275202237806608372724301498170047712555716663755595861197536490518390678535482460716459413217706091535262101327654369684544093345808623192903427586854226009495121169353662188514211787785234868850270165454324786264514577972397666696222391219443839724319986039445217595523784693098402819381005433526644811614559532727825727113433579544024625744008834880111761220454833251023616521229121917158923114373934574642312845597990283288228609550936414150681410317515528059905292609249217210616391036054455607063762679516475714709565931687525306073222068120130078698194421703035005268035028329904891083876583376054954665841141567452385369156113789546640170724332697563207430675066255929875170081877852521375623018182855497387570703555254829597634553601833641842543853793742383786563024225900325350008560102813092288306116843193548513688831953532751436484592682701628273835134215107277028844268506996294800535432360188356900080690380501437773475518070574470944411593925264537384249682692342141436945729485911511221631818034164179568249759522214024646368796459201201515893130247216977864346523834972445654612902759216420494625119192146885534159326723614714962520582226079834024313276563076541440760368056175310969336546015418130276244532638765772027860547292155102904273653890021717209339529086367403535492283850422564771942827183686805577285818478707589082196258046487652450103062817585471999971042985993462373275630796336065082296204899552461784083573215960655993491666738871330545236593290742146787296698786722199701208730338945901098791594583781591604523569206184872779941374820332289715675920712573439098014015364689289003158406842076282836901869998630251806344516538704182156780387258713487099837831904882095624169849439690398359847218425815906913496)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4575714141275981034693186755702,9913353851761654352623507684466718641515608946099530014435708078666505827112192188835276284599479,80356661767205336419247791762621884832238187176470805066390713,43242859928264339102089824987946170,43242859934308968200162970861477051,204715715834672573900997509266607873212,329668746621658106478640128922217880766,9913353851761654352623506469638022099114239507108543730806263239271552316436291362249928242994409,81210194753631472456691788520536816609287519686202089329745734343297234095291684578990654280454741325,2967459650111664072044403768357703108926798,9913353851761654352623509451313783419899938529397030757354223906150402702731150310441477577219425,149014967221904843083588640444414071652928013585984027971869693764527743616466310536803440005780446674,5376690679688465039669445078530074550219199946537063559380817348641807392633452879341788161904815370063016280801467801087]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 9088794065474094764956350208892209401059508693501483075241860006276384460777515259387282694887728677989680573363689924431786600946954481161404341118577254906935884833605120285151592059528927496024325098009128243437532780725705645752850551482490160990681488699369625678160526005224409307426449511603711584798631303687944710283813931711121912528913270444170998861813283497046991294863888953819030519437582790501408729319865764159133339532262259763762471963592908304256934435647797595533261849754924353094938349091451052123085991168623361176533269707109751371926297078447997178323766702535067486451213367109927657117280478286348806222030549964361889830450357400862267628750129748789765534267664841341713154585160146647598767515417039852595772118666057605679512528251729830177482653156771442487353256367817186203556082540305413753696051147112727026680870757833372047026160194073148514784481380024384994392366748555517530804092481923072018359530301816049460724361279521112827564899584935280417284650250038284898368412755970553276199949069979563662907407877488216671089920890809858433118075617478739529042262932104158484057820127899138895843964641439179190702621546702060970171444940421334030567588420595713097319195167333312458774819715432639089536699501328027951464132133256843369354019635476921684293532435658135404276317780112708988637268716927074608928473673191376467764258452976755060612817521153104379255269462973148030776832185602655592902490997384730264338987168163062046203570429775062887457514388932131317853978329402387080654861827982665943411977133602541503034183745659549824705658077522394462732989300565780247398280176381244002186250396471696923168400983693234862289935562781232509198081663000284948228949348519324386951111379738910045614425502983213725119652002274729338621209898741383697947622688689340083653502704609293896452111168752066519671641911453578843037465717295331811411324892560842338974779030984243632173785516966472087658542243695365417248503031703034025032117974705617909218730401051585101955258086754891769870965412358239674904128777428073730812497656194261142734634942712726850212414701574377562902912607848243672582518689902284016744677081149707810675507939527153533068891605139018345644186512297017213974767631711767878232198602157156906349201437195912058045264141293463529656215490151516455039407453426099932948168634068091907634104364540267275542018192628597859944286631231000984483556479546619133808389626092780676849399225514881084822022900569323592015695394224181843584988357280371516474080390379826003396465336409286914111617000876855026957340669713599706179542651681458941450403112350713983774008682809101957607259245058280935588972462293593311748581897964760835654317616687591923024588361718768208207281266196)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [627198254737887125332998261791153182204232278036480630851302532112703219946376517018198809281970057617095,298433754543887803641989694055389634250,353595011656118440685056017081438379723,2700650360657697224210527417536525614096078,76661127558107006782925468038532605112884633627420121127267595635163298840955540700813163826698065562447302991569,40891804034951787901651199498919635,38332820853848377894411594561647306397127846602832338637578767468578276493389699101884177916074399201794847776468,38332820853848377894411594561647306397127846602832338637578752494763072721100141443139157358266395580312544452309,4679299420635788317188915351763587206680645337259806962595064388254184142259484723932573848009208420026654422,38332820853848377894411594561647306397127846602832338637578752494763072721104793903423299101069513309285832040151,4679299420635788317188915351763587206680645337259806962595062560395882899860711279869689791071080085257821912,4679299420635788317188915351763587206680645337259806962595062560395882906506851238982392381023714702545493721,38332820853848377894411594561647306397127846602832338637578767468578276493395681195792490816818952509952612212442,571203542558079628563100018525828516440508464020972529613655097704575549299403232405967992074106455563995,4679299420635788317188915351763587206680645337259806962595064388254184142260214969911303968409124400344964828,38332820853848377894411594561647306397127846602832338637578752494763072715658946804692498768454414181215569551069,394058394784798640500684812595997785357194520551257299018120512809925795991465501795338455039665975450668018956345054,4679299420635788317188915351763587206680645337259806962595064388254184142259403594294157617978005347293568735,4679299420635788317188915351763587206680645337259806962595062560395882900525325287665668042004203992088944352,38332820853848377894411594561647306397127846602832338637578752494763072721100141443139157356938193978207632465633,38332820853848377894411594561647306397127846602832338637578752494763072715655623572404139523672561030041528540898,38332820853848377894411594561647306397127846602832338637578767468578276493389034406756647042203064000371595779811,4679299420635788317188915351763587206680645337259806962595064388254184142259241335017328404614613771967635172,4679299420635788317188915351763587206680645337259806962595064388254184142259484723932573848009208422442573541,4679299420635788317188915351763587206680645337259806962595064388254184142259403594294158946179607454084603622,160038985923259675024308791765962242050152931340034289735390366185733413525684177154301103006364963880797523944009698858293465936877720805095,4679299420635788317188915351763587206680645337259806962595064388254184142260214890678305012996580737567268585,3046561925524084702771428168009032125428108631781097771892619450022879006470083850252864324932735784785426621693748682474,38332820853848377894411594561647306397127846602832338637578752494763072721099476829141262481150102845419679751915,24957435293893302142006753274595967977174177324881372793064958943294064927845964450482844329151568810672225578869688111308525,38332820853848377894411594561647306397127846602832338637578767468578276493389699101884177914746197599689935789806,38332820853848377894411594561647306397127846602832338637578764475422923239700522620737640513126774946444999761647,311059554472669970953502654434776850161,4679299420635788317188915351763587206680645337259806962595064388254184142259403614106036015893928710982704882,571203542558079628563100018525828516440508464020972529613655097704575550110699614133592819949183923494644,1039012195198928975794946739100321785617767431118949801907317036309214495057063054499251330821,40891804034951787901631410705538823,4679299420635788317188915351763587206680645337259806962595064388254184142259241364732727116813579332165410568,76562286955308486979125764378802878687040073002500077008215641127038237131671723105508039999453503242,38332820853848377894411594561647306397127846602832338637578767470040759385298707937546471123407768194771643899659,571203542558136669551755538919301710921925096264292208672122608808124829888028073550922506496351599173412,360820133009094493633250050635717273659543004652695704144020743814779881758308705467414341003443167144920020593330546565676375846,38944762031595994302880543442181927,329669314529127012710233048909237198632,24649501522287159358119682382326966130008375712698908691261672218004498129837600382761,4679299420635788317205327565029669856978082920181422134104126430895467159560245985448307111789031670853771210,4679299420635921824548189759611861757330055093307565655743651857865307329379701311367625195846880264473124842,390702549238850828930340892988292133520184873773080205322791700129643427337666990098945597471569400805552158605300039232664160479813066389586307995758339453068050014205,2384712572837445095030308259032584177976949170310475739412196693112454648533068347324330840790597827505831720886348533713084243615743]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 26541667389280829972097131440383923729150483950261125705837557074611792634254776784225114188794679639219191370642295758180743038834693351718601277315135949156222846394164021935747351868623269534914924200523079810021613022900095856997457371242077243643090743858684424142665546943191292172997757967623916313120918380045017658427417941361757948634182136216474917309398640088555002428220705242188472002767621856468593643141804647542740502606926876597148906929100246240543688062070450120474778401580187314936992235717184443493230105110900505048375836037538482888732472078882085938898600387665437949097340236236752746438387411955152481009608336216336851212091924901984497268142820704312964342078199470212514034038445477346002374275520590109096315934765244711325099193916927440919184169539405519022276792874028187368594643924126371486978093674357218766747206357926888779102054348790664582209950612644313231553380492829498964497477133951606446360608086215031015802452847849911975341459542269291834985811669731739237143256293660456545790816988348518177704148937596835334348604191966680298033139985358103201836462132108466257118280279621099860710500156572554761274634216883377042191053317755287489870366167527780229578430114198097048584592137110896673164567576357250534047799767412802119914303487586807151222935651554260060794640459928614387988898716234929510205000246551830034776628753882668655697943008397731836424175760108158524816012470538529197294601122942740872750672352156491740880341395767798830682636209652968234736169427753302776171128004186515033394355735774089645585605260343724091940742803772208575893806366538997512640072045051622511954870052755138406845492899049401994013710662794187969504268904386388869407921893698962779142353360506672281853927397398604968871172078145443638683159397659219167562806050763904012209364221423141792433519757092503355252613379917826393007189548682933878067480154071775825640375755102629297422589625604097038833787540214320009873304827907235827810251134751721682260288290769110830985418429093077221889459641876115977708634634630240887533016673006336810340058167618227382861314891501171835579165053633750985579107789813251171268956945020193493912465270307069558210401033748576881162281331228998454193800461834532315401459278092230351418903101401112844992523744887421114156639504865050237796143837109936810015789415327420445563957445356159172928889796752890175795531042137195517419522317952241071602347457857509799775813716830021916257499636031834414219295355947150947189072629318643623105783197949502295172663863261313971459719755976059905260165493035124020210745749942085091507556186070216077427812387458468456684439990418784908316745942416574069181498767280908672051726875426551502669157206080206870057617386469033614024924189610760908616639423968066751866996763291665548601621882413985295658114034131721456803397695370097727442577322732196550154765470470553286823825026177796954576)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [37971087498152025050903079949606970,220665883797433188340466011341791076411,2700651025758472938690081447459029421301841,9358047797620484226431331547672437147568722769189775321701705375274671318718664817772485014016317117484343378,186363582487442636084636876281498763007282829074517,112497825749082582939114511650876170894565322913915353217638504,40891863459700450932625502382071913,8511596062154764362619817532983847207434920322678540458174693143051480969267689878485473058463852,620620080794184153036454406105323331985521433622626331519802652006436270219505475167025106430797379444330314669858928,289791906470754029510015992413751484529,329668746621658108987397322946716901490,1039013191181097849941109809178074420645262502289822218084357657443195757204127971011905822835,980516218044207988565208047732,5120292889207398985756129337461,34238985495089327422093532638322991,25962128096456822784548699386716539,14986323062073815835366965577649050071561899852712473090503565988727452553518673145634538953744786,1005715116232775266845981028692229986285242149403347739327886706125426362145664320833265712953276225397237,4679299420635788317188915351763587206680645337259806962595064388254184142259484723932572224533589351884497399,552897732264013888653274166743736693304377417461584869367404645470208184391415418217203120105289886305835743187149311]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1873092584868264023917687547368520773690819632980547783738913659176984536371186812450358092656386665971155232129776621664380102461104513030760422367826312359663250020549392136116975940946791654563083851295025164375238372221126778620049218513200617808464728957138717763861268881701280460292980081927619908489683435062880110276837114483035177361841787087806414024162579073310253688296620857739064271616764303417698901413778321952594780316870022807597145856900273746976782594643561623479024284510920135195689520631132650903841485616352521142544428378000725088939342251138548963601592686544334540941987803831954892593923961745928566406861301897137660923858485784750728126640926486718206147088983374170302038357849999217214650184522488172563596377726842894160756186784166232286769587683912728981301969370713195474390164999370651423647508944698541858998935961868640521391945080401616717955867404915866442995541940526636480234872749391113709151467014569262687130248853252013488292830099274150804432238571150355466907933758753447474854033011212667098769097522712021888947799549583399254266591903632259912767313950986104283768323464654473574919860787308782276570747844902461005573756271233938590367442631738292507712828801672849040302964736940494875293226474648894105266430676485942803503447576614865536038340439656261308878325633710452651837296622042637654687803618887119053199211362854162239264627213356215272971442237201149537158588202052209216432309048880926414144745055104083653885224607271997842983880619564376157563240629918651342795366363879695937354639998860007046892084561628859983467138416996933931261696009674976957517425273678823605109395764672062608359154108515885915900089890526675177097040873652887238939193659860579637754631176417485881777727171879989665014556837346554323833930093057853481275885759527968386818338565002715070842585384123517830315707139292842459832012394484395818893858660232508844005220203926172044877403309417684199826596302959744328667422121723037395164218499357411314590341221055787437226691429369487757363095950411914357070889055537203740108934850332363389317734625670266216140378010327881873989071095513410968069183585230743471792502901348957671991340258561597987856156490468898256878277804447462718230120477515686870909982398389873072273354218581357075238343237340331302124588192970228510240968075206008709064039470629580493587103285311757050239573430034271656054018713071945336380934791293492885679698207704407045222429693946291766985437798968439063589714742801333313508104102727670386647562280220736148896618390045163949798174289691973430431260105664507514459360273420258506570282158642738457671575559477385172918061005971587095943377863177546181095629413482930197682143061630910120911790238014568738876713598919798239356061651853593434830739785295448807353842176211889530581245442159094006485)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [44542439653297771605804686422221417,2971918885238878075044011361549288806371245825701657554640914479835705695359050347,24345959507876889190760541074007951291053128225760950775428607236181925331444682564204,1069691426925276478632840241774,40888108580347524619417267144260542559762562631982818881866296997284437645263461625785332504161118853554010956399,609280296867303917101282881859847047325410882115108056096230402548379266693104018061149518727199888351856,4991224191936953688893709368195867011689765946286965195540319457676322954079460907601335430438156507635884657,4991224191936953688893709368195867011689765946286965195540319457676322954079460907601335430348080117041963634,7339766774710786957524906748675776365613780305241518187882654089737981049396382044343261338987235701975786099,3763492480380742175149576856180,67798660243220823129543466655934423669,609280296867303917101282881859847047325410882115108056096230402548379266693104042240256116753751494206070,329669233478722801114410671000509653623,5159836853800137316764074812024,5278669425574825219746456314489,334955385490206921682266252445782364649574913081203252280248705001754113189998277638676961541141748708663258641441402,492563410275784838531382518776704409150302296359794490345877877432028979552823714591376913351900142361617745030783611,492563410275784838531382518789137854325796498331230421023134396470780980321536330356635110361334802223120792231715453,334955385490206921682266252445782364649574913081203252280248705001754113145396787241615715258070312163366535629480575,60127369418430766422287892193341005630422936006558292958584020429149359207639440018272686353688794907061306630784,4575734696852143495494330950273,4575717769086439512511479325314,4991224191936953688893709368195867011689765946286965195540319457676322952749908145672333503540821996773417603,285804709201811064169026026941120455300,76562286955308486979125764378802878687040073002500077008304844107833089790983598176729759284740596357,26611551471291587848570910898627207,35535793401932841423062696892355364012058399499175156084986796245929467551164691954031991678790135103329905784978818298126984,270801414923405202415777036700581374043100863849710742117397671310996752150913533301350527949055211195496863318975153530525033097,44045426392711730179840094071742831257268433185143518572268157203952622284949793147872278002859722188960559576019787887780490,13731926387110321368124134350590634615138937980970755170955,19536009023835409548865819307368437750262809001469029508714644309781722101271895075030298565862254296241622137415974077663113542780428940,651406505496524476700729204790561894610532150859053075595214733188520161315337761125769798454173623109468691309372046,74375036238684560193027695539532110269215195570691901378934375311081453453748049522524070225788379793,60127369418430766422287892193280297234778550158529988928367217586690774929813155969368569870989143445302663029394,34014232583082358616608751840467900200392389016911309017167114818950374035,7549206365990832622698693849949424204227066399289010705830261705679508,10000865737349224923874412490540398087703939399207482681484086002049775687720785442107994491070412506655728278,41944716373270625256885196192719511,74375036238684560193027705491408792344567214014906061014426787435404912613205029093911241382617522840,1486422505706709907511571975740275187360411,4679299420635788317188915351763587206680645337259806962595064388254184142259484822972613136839946697416221340,5120321914200544736655003853469,397747368002151592428151455,314022468434725911711019782649014734005271319370402518119045140437099092132665772275747193626561241627713652337517216,343611360027686931152521571837562430114,42269779647145509667787327188378275,388075961733464935182213799,204624547698709936321958784818607025513652978885294,5199550065941045826481528480431,1256584572308667986032736711828793360651860701119561224292489433186006196865063197501343463028177567326901,2341300877963919657615828588600906279723702,307072357441421165152500755487147991735,42269215117471162128214846781694648,5397655544949553005479548592847,4697656369090224535407524961500812800902896643024803705001306164494755422013808631022252502539268294266954448,4697656369090224535407524961456345923985653167014593682695697374546268836352337191521931818208101196951036625,69726994941171829658663071004866849888678714930689154739799220309187520534682961361598198468755694290,74556815046993198241716565973902954072041027347397470351344785840103444706039193390970111984478241701618851619539,4697656369090224535407524961515637806828034815641442397751080902562130644877955767411563303234980865141482196,10294451556350441171061377613179241559093302028099850018377653237114952238348336688177181681507819668633658078,38332820853848377894411594561647306397127846602832338637578752494763072721104793903423299099741185584401121125087,2218353068111508244670319041470579215419988832126161281142153353778889923593750028734205105429045776866596588190220607583644123505396,2572469597589653794459264751869799869393059684000398242626113281713328617287098361696835757142215975077064456354148754166,3179247645980662575742308885241,13732644768510191430915183092472705230320383196804416971550,26045099865821509456430980313719639,87771946927980508229809273490872948708560386059292103764166111466620077930449047156499968672424633189,719027789234016323418597568437231195820526682598039691068211894205926700850350192994197163042698625655712,2236825158256641467267631672620882367172158655821403764724473314857918845950545713061278360490,48253138119926265622078679290984900153282954030835838415110874101121776175249702682129865995496725555302616900606,627198254737887125332998261791153182204232278036480630851302532112703219946376517018198809281970057618431]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4824290648047971684397353369542784294686527146180907703066676392115907766681463403613222811173119452014460427765986913515156291576106670649656845197180370546847787426424740496746305365813899095744402007946518147071132470335327181171416343905093760561210339769752203228214772667542777279756609295027328975114184209158386930371901147689821257407064544504412016070675698906756126681868921259167278787873118686898813190779582025971007301938598469891410152916426313939063927541991570975264550607688801528258729007384821825581451690041884805370321708026419929666540981712008196694551561352953448664556348924736153397783736271710175694247470928103716535436762817984112363250828316578319003664363016567452896581989516916804547006425657884242347675064331183957821062328887130945907255513787051382677979220590303824229498511529738213059008782184837044817916850664427537024403081773203067657927690079953723032322226589518318510028151837335744150647519130783795646334402547168904824618786837524647858117876986066586560119731238612610721970882221150320705529785636027641289828081779827322417065122463742281653738383756919103527319858458973798118711521780540837781305861692773479294979471325148387325402676709322893907080608808854798262920342715966732482324096174804117293014738409764806950019551911230936680312462380564577790540556926040082088770147678352331439948186188292905730281894259557207775239468373826636809194750360650073343171023256076469297629914990091606759888328395710657502876329211247759727939563682802022305495724044786174094301138338330286923481534288484115715236519379040347006280754807868717465354026464872113151341101800838962349751084104745604273082089571627036743291349329135060054085586038263729892910746340472054431171757115923130480386795830511610860040121315413149526082956164348795654818822100950207554176743214802735121419034040259314904477488009123831538660354787742316394783100578704090385779115846822957597480653922680450928129530945100947065202137803257623472110732318196517200220165444850722296729323141955411845666987168250681030850421556458270325118957838598307029772485856783505316060307329358460574633818720591884305696880285300447409402561554635170833075469704118340502723305222945915585141038538259397183664838191267988637285560791485272791208844634610175878604873463092085755160340292977181057652914680043198894112855726752592267340610999016048864523007398011826383889223471506422045581237313794276020442004568627909745028943806075380763408446900637592745260520038827185506280201904338395802873614209189495399089731650282909396277453158365547617566463923988287758008882010016754305990303149868849004353902055553270903330492093513050775115792045423416366098061524796346702754641723475710747898243265339259144901196832471740199893711024571747593443873334022469441792481709290309547789218274911788549109063932614699056254543602144548963391867356731045263343130473249559192691029641634115266165210092655066938768551335271007582795888071171208347745735992378516117927194835135677526524010169446219332870090038503156205923957046598192897290969712597)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1307903929471679154482622022638135271251251667978402903511124087874888948533617502355646948812,4679299420635788317188915351763587206680645337259806962595064388254184142260214989718344596975208798462518733,34401264526974473646414918148335055,397742645509565734193309139,397740284326324299370702295,343611360027678466310583013600007398873,89959197652763520154181783859621844572708546210020199623960403006076314728213356493823149143792657912,405140359407656326520637939474085779759987143408018676797032637681882818404251719326209269533570437264346339591955967]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 11830349711270789828560352947141480037108451139897937818299099245531155736422183053627157031405350594717378179606979865998038786043899085140911171376500587734647771004456166063520005338690037594585051491262901855629815572868628637959355582982410894846394041930640675669223278366875024419412842530719969637140500008100354513917757613574479869538578423719166810489538340617946476887764208663783040427596002567440217580456620959933852066005055213952864671651176235383430198874847421632514763287145076991116909851013852105556879753106787637889905693618099053545430874754237014783074346210389698743395967233662867618933870467453486407488563432354040348708935644158000643435837730345627589558558330781920757387201037865933462678795920371119681911706007162930374203046773540352983674465280179971882068972590152619973914750784807688500453285886906798065821472862966243571761435290971126175363960977173495614204963295091497119014431250897213147162693880994107323626156659278896058010111887713534189141170820051098642273513581367778112009572343845186555392185400499198783473734444267918122933513878823999304231532675404533019623992948111451135319117422721328828166779281744464124099726806533343296104336340211517086864576984684286589320382605730544839224351279842499360234483593843390165035191080026713849651241459344718837406552273888917251094217958338546271134082830215951738812607689217187028439667021044100511148863792079584146643574417104535028653635956725601199460453153924705001931054196665761953977059652438840492967066709973975086023570394197738495465464406523215465199327336197536699891088369605304953601422668217285152416675768464119198328016585587200206884313640368108956097734101489141023210444897403249920698022228375608264219217421151390249840119466068785695931444199961003560118385001862092319931543773078000389362050618050305348876282287319874092335975103890792576874870635106512398326282850032125580497638596014278588231534655977418882149594451759896256037516604875154414661045614687799600274329923683118302801753763623454597586768782892453711197940466870503755506559768317468734875491206216344878295342074586668235548738880501183617095971272559317694873029755306389353089489809951522452720337006612185625407279768973490446028240761021914571939290283103245226411368541980722484915187355897789761235627647801404385118175633440152218202817600064698164719338697511786763741613231443521488185523095926409322593318718061107493447805094288032509527006252341923259075713347526795358238204681112669525643695409010994504166502719282802426283594827783432753918401006845548571057857711679399554321237596399270846514382306059148719946034802377578052147629854952915780080574032287226606882636945524030904667908359176488020067686887761328683526297223747571452795809674334286385069)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [38332820853848377894411594561647306397127846602832338637578767468578276493389699020754539500139389781121668589105,329669314608361218967845431165408781878,2700651025271695108202441393321888502425144,319035490701483669729160002654647658127,160032398925138033782209659294637375836851120501969526017210937516344212881365435458000111113535344897850852462343453607762702142993648952986,571203542558079628563100018525828516440508464020972529613655320831814904914829809504620402741367426623225,571203542558136666567694466512618991993500600505982492888824939821438875801461938522640155343438429136679,38332820853848377894411594561647306397127846602832338637578752494763072770110108092817931622503588581117377226536,4679299420635788317188915351763587206680645342196722442653481389679946556873694747538853546266912522867156777,4679299420635788317188915351763587206680645337259806962595064388254244036610064794089684379130726642526299946,4714342874379803979978128140075,4679299420635788317188915351763587206680645337259806962595064388254244036610064794089687773655915172148127532,4679299420635788317188915351763587206680645337259806962595062560886537420476610908302523339258087250778498861,4679299420635788317188915351763587206680645337259806962595064388254244034615898252145673348559877040156813102,4679299420635788317188915351763587206680645337259806962595062560395882906507013577494638696676891563323926319,79967857157704109531498224274835110695293920070567734764804444052350929199848280830410266956674031730491245307696,9853441257835905293508649666236291326178483701930956680106295309103925251224618654125991132510909339378231089,9780049302124223005137103397586624544072993622277571684146692466243543719189787140267750538811385317408483122,9486481479277493851650918322987957415651033303664031700308281094802017591050461084834788164013289229529491251,571203542558079628563100018525828516440508464020972529613655320831816234791922161551647448162955279050548,38332820853848377894411594561647306397127846602832338637578761482633926649922176893966618069896109276365011920693,5406899704712899585503791786163955126611826775055557132507312474950780993350922110325558236737467910226906165969808369462,4679299420635788317188915351763587206680645337259806962595062560395882906507581484961122501513722469304870711,9780049302124223005137103397586624544072993622277571684146692466243543719189787209600856547839680408581154616,38332820853848377894411594561647306397127846602832338637578767468578276493395681195792490816819042601739053279033,38332820853848377894411594561647306397127846602832338637578752494763072770110107524831230929046542069056885860154,4679299420635788317188915351763587206680645342196722442653481389679946556873694688104430820095631211567884091,4679299420635788317188915351763587206680645342196722442653481389679946556873694688116523030131137058510579516,38332820853848377894411594561647306397127846602832338637578752494763072770108113926295797069953223045171743139645,571203542558079628563100018525828516440508464020972529613655097748135681734320823584023052771852762064702,38332820853848377894411594561647306397127846602832338637578767468578722546420583284480460499711044578895712069439,38332820853848377894411594561647306397127846602832338637578752494763072770108778459084819322072718611375422809920,4679299420635788317188915351763587206680645337259806962595064388254244035945450796167000640821281971018770241,4679299420635788317188915351763587206680645337259806962595064388254238591427580061151585226827563065948612418,2572472061417274668736674059460728700971182648282337428431217790779486810795765193339286618190821307239400988974279403331,13993059674162261238032777477808863097193860558562508482366560637563972862043713590629582822497947726573674598840602760796136978748909380,571203542558079628563100018525828516440508464020972529613655097759028705322077133925519563576253322733381,38332820853848377894411594561647306397127846602832338637578767468578722546420583284480460497644973198447376181062,1191613929833533011846217874807642559637038708784695487690038056111130132881573533434959505215198742030151,4679299420635788317188915351763587206680645337259806962595064388254227703056452589013212335292028777090099016,4679299420635788317188915351763587206680645337259806962595064388254238590098027269509606423993332752860686153,38332820853848377894411594561647306397127846602832338637578752494763072770110108092808024472755389427835440572234,5376638963954068625468761483367044831209525535295839669466327783685622837518285236476778566397007617569537054029341894475,91052823015155026116368025021303973180033112162475614043571804809934900961044600278440066434172299084,24345959509688570026838384286733782260389496141086221115255558636595005735614873184080,42269304273333688019813505215670098,334986226591500881869254932034414716755,8141538270703694170221103742613520822629327571922811922260,4679299420635788317188915351763587206680645337259806962595064388254184142259484753647970936858651302528395109,41944884762134467978513310139262854,13384332785133133236515416742163555805080812721305846662105669935198541715936938629954043298031564,13384332785133133236515416742163544285343634317024892547996930538135860636387585257339274655803376,109644454175810627473534293951914344496637334710135938617303798065462355573371184973813225529815443445,135622929273407933811526120323090256652742450845199637729687150313619098831966730449942151586390321151]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 79601679019902341639009040020090715079941345833291187819035590148477980524426796198672955500782423461007173453727235465471372795612217948218008416376325137273685870217249390909366378724090722634162590410260817133016997365584103097766512292404774830633204119624560929071549641987090748915107645567393109298205114150676348554984253141329034175208063333371185255549294303960595485503346577156938625086180763260794844468173830916992734875704142082406773771446015476707723776858507554383786637849713598837550816722761333771095009118784718620350329138529027307329529418976680658304616446338796902214477788375681323431152507692410973022903503610234863583233113768497852285668074800928832711960639025443045214962467997908717705386497870322061052172661835377848437211503641231065869397032361960929845530058293785912401825756793986506391399776396464031365249913209082443787214835839476771621502793400828740895152107447196896982503622737641833006360353496471833382630793390159175561062631236534629461757442208635587332075591748529444706196078315851582633721434420742156354638119977791711070806994324138609200704590900986914001224044656201365110085225758289504579032376982182073134845256194617607838181016526084162736864136738990197763621172551304176048219592526090106613303706430964599867491477566124405724923940583579156252500615024487453817259067963553136635445120276338492539599819983553433401236942146334813880202649258273192416252650712613853690262610747922098359004894814142856128090942247022271045306683059990053035249809616658154114425627550433554164647300349407364533211003227471774220113539933379940773350870444725752738182503928848193555585129525674736068850429914763643551273349087375526353120816471693563012674992111236118008599251230188437062313188224001470814562906486506540345515546628248367410845839448647743770198882281846220886382986591826407345577103922479171008946828512826467218334507899991097637991102895938660937124096687629425567213639971381768954687468682796078443025413077617663680142162786873591055010078113410678910579215609021428929553941237372198382519577524054473549275773222955477415708892349839709155336140368343235844745155348117620900878594853711208545018008481355014192959959184130729007162246045937935095869288788968051204024940027301741297166725221558198627376670348295555080329123323335952861159087537731017019682533830161607203454892776898454309550190278976253366135059155979204130825047936622243433189325660722048530872656351016542319294048374105239391241108491830997671155153405605412190738243751382855033583894210703719066792319479169521044831996728667942704532867629540539836363044029733689506394710904523433737485079639831692335518239311827765303096169653344790574656115599377771777633057601606340015142975444189847574239021488068087025015681663564156231672634105435156010207871756997762557074336972396858806924224918000687723062474753205339825301824626474495975163362902431892553224229558202952404031957957713368448285458275074184101199008067319672534857583471920145532371680995390699691490012782883152353161)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1633829685685196928285573332783635777019486610964952703612906559771589956495751375344990529642,5397616855781478410985436522603,330047522103732358644607085,74648442579282436683574268269798495015236360193767712568980008761206156738104950641268059189498980672,135892063635856911436197757665030149299704842084270750080605436509534057989647918405230743013029947719,9112358713291313071725374544653136598539594750215785225705567475733173429944451982576665502001480,38332820853848377894411594561647306397127846602832338637578752498417139150103365272113865893417146265548697479498,330042799737249488999393612,169496773159288726130318943305263229271,2703754143861522418953701402968,74648442579282436683574258317921812939884341430776520770378525261860253467058954917313952625857767888,336186698183844249157649972449409904362694903251606725565157631810273287024848546202053109409190319487213599881013713,9119562017218133811892898731355726421380141740177890409839500214414212090717364509818193056866422227665529322,74707452045050952187026623423204956911489622551459357807502534215100533939296563059629925744412282639983185078780,41038415305645049946002193902455060129514606139863424587960382918999010270944698208951396870715537446073148746239]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 813499083145607558599595288082886487905926725694508674263328588232079715579379248058721292581810212508661206586307330859447524383396753982987878626590336420493945476353517990211267665355658633313321944707718085025293903057064723814080935044163263842172528819730564682747109844591484923026512477427918367688446188126451606587208489042638584374033928922931749834805312792096614428929600937276229556876076361838988295197608889471561408593249720114440301629813508482666794033947811524611241528126590840685176600317193111148684797065509448804465754803594673654978467889216530002928699847310273139908980959607400810678161286379798877228725100304077345434993745314810737490355718227833040018027643538717607428295535797826524795223063198082200674773338717090240226514999662177413009250228620869933424220136198098839135454822305457940077384165129441884694654553039596175787131818273557896149597381926081232724519082642292652751557165721903857034670510878548232734946602878655243369555214302040601055312477202094833648739172332630417319995721255419411946795592427226569403921891416499755134098945411208875823142983213679243131861912077624040832519640374830172176497731540512801271960178183662038630541075766973076339097083303671725797796797642791702206780007049133418327283414807010539083940283583839497413584122738933858321461448793582574412983428099470090421541861255348896493613125546642509016844620329306691047028981875871114981276732524831399027114433977306998415101651599035814004783778267279617884866006534538909897581114647058925363379909284745071955192859341212784053966941362914078289344499239786884698113666565424388644616533895808444096353060048696769862844396495178380066452463756993655715883524152961605121617202695700730453142392617364606445824097150823427287103617138382546897192356258783579192447086138698812452514398158093364254796227750838048566385839539309569434743493573106215836609101973220220943991288376994208404628484924219226469668189159977189013562314284409320750100284599130949129203387009533469102571115996934479367334422443753296111148771752283597430633302153216529191731462700344184442511609371007297688998130238742698997238524139254633484495636771372615889396125691435326171105756566131397391945213638440365199502126312048770628444242927649653678116561978293560579197540834980431782716965147951135150901645498744309739557126505671982165996102329372296492159106137014298090981685654160201835136737208357457739088369824068583134741453083940634345350760142487491457766822302163709364259217218957655768528424485067493102120883019424212955687836057140903043616872617084699498280764020100447814521465440728757291374013632740807180714352155294301575655919091871095185141729511154662019145818796375479579200507566616394316987928379467117793313672392413142826479622272715326451220352026234743905258815472531193576851960844387780)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4679299420635788317188915351763587206680645342196722442653481389679946556873694678200910505812589012374891205,38332820853848377894411594561647306397129282246955602688211065665478132271987441655698374619965761806920723835621,4679299420635788317188915351763587206680820586786572593775764851742936068357841969260340279065271174086896358,69726994941171829658581545230203676323306867283382603433367086227877732100240917550840557322752862951,38332820853848377894517537342681762299757450412337673780728917709458177821197713956782175273356713037942352882408,4337686864567538997599388621889724235670802242637723067333342823500879356162214505567279220276058923999533536778345622249,38332820853848377894411594561647306397129282246955602688211065665478087670497044594452091548529216510197711874794,2384668572621614244316675229364474530903619221879187644105435576878110502794223176296476394224720170815212720228229913680862460881643,571203542558079628563100018525828516440529856785470287326143170378775710917965240975058870523013693025004,38332820853852205650104762703919684767762152681100782517758142581532304944678804239799646010521497543786344065773,4679299420635788317188915533977729605462754505304268477371557924808164705463865601991995038716109443771247342,4679299420635788317188915351763587206680645337259806962595062560485107670688881876908490805762095354203974384,69726994941171829658581545230203676323306867283382603433367086227877732100265096657438583874358717172,4679299420635788317188915473269333961076906477000238260568715466223886879179816697875512339064647685127645941,76562286955308486979125764378802878687041278353167811875021465797256246044377234599470199496824171256,8511596062154764362641529543729087485551070965003120816228165199328254454392668632984625313065755,571203542558079628563100018525828516440508464020972529613655320831816898756823517104231615993095993273117,571203542558079628563100018525828516440508464020972529613655097759028705322077133925519815797626349136671,4679299420635788317188915351763587206680645337259806962595064022878774809533755272051404957769191783701523234,2024940593141418256849114904958236383941368542548812463735045526047631166050312022932202826539,30659633407610508671248792271012748237063970840651249704381531080031875051035140664110,571203542558136669054432302532131705208949659010368701122994477571317331294468974948734683372266209782576,69726994941178792305626778596475945879185995283100632393862778795758661078152574473621274226950515506,5060991475183430023127602637620,571203542558136666567694459101925280818744066731014772230132344755669672537284412211429060248746336562089,69726994941178792305626765931716185547727120830024147068622857344354088273715882657948023361451961266,69726994941178792305626755979839611308870159394496941710038632577595573922173470310875055799740246970,949721497678330164068661153719715084531793155734348240381621007425162733427059421471683906170028298447862,2795024364603355056514830805212351732992620772975239868312815958256970755434343456414595512970231587572151883505644477031259006151678,172635677713455227234377884410437097757397325359797763875108644528820279950991135748015883945331026247835032835758054073404861439]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 69787578786077159697834822642569618107330126731570256559534969927313837035334384029304262567541559450328808974357845932314363737528467867140133068467883044828474326789732559068462570865197490479805655332529628892951327040697463741044450772802753166208257798488825556239434799412871936517602639503474013342866061636914618668385149188797003978145002349069268556991258268422362724262925097445160709213358919626039104387064235403973439739857965470346050227887831603822795154523400232743918707249790915579224809233622126157275018723516490621637861543759833172993672241567161111157615234408059728262421642457165927250267937820105084731516609843810767200021995344689305608926294986686239456316793468100315747555102418893084253275758705770744682161447247406945229277491096962426020588740096221558371733077429397567653022986538571810582910369086461386827123276680622631486029261650101490763369108243826237268142567838004307603501364349619733621138553349574314023279183422041077810722084095204867941320069467362376895704582964109284293296261508616912270354610488695819360495952543228482131146520196089696828442867277150228727675979528835458076550697746097279190551361064600135107605023421639095224531197342720072347165167945057339037903309916271173777586513484663753450585821175861614141100616021902204295352355064355766453372929575187887108234916819231097028012263272246840035770814555268017401535857461693164986066709116649889245824914121819688861465446285857491197410607749556078074281435119059542501110325299493149896029184423941767561600946294617371400262524524983067939387699309700993673154329092746625925725691937057545596455947395498406748118411171586243747746093578334572009401676407594647282582575665656811304452180807885511489741573597582967967706300477897233944599800684167981405973253968493250865028861908226847408711931862752205152061075662751143139096488847421540324227123040948984013420608011628310920659990731112507210320644558006197229889348541493257254039471364199253969442864652731612480856977852074368090929021090071980755618583044983754531836858708834974911264647903148901451786270770534496671562857218250157964540895148004324064219459166583642328504761009014770338756000747119193565152194993746295152176578965684050742484162877320787174458622159388355737415910047142380008984193678999649396516058233971866460050241414955342913709329629446920250371077591084758724183065181118157479766606515609747279526271529622161464624416972197083038501685553811308760794525298020975951374078259252707484142150822436453527288617680620892401933192108438275247716690461130344629397364614239831044204078417716721065259766856818031642762722120233887564267182094702521332353268876952578875100145972852337562213774969008827878579055668428110385961890480079476470692030779843637433671587563763870513069458098503006502922898941882353315832122479508431968284967169795473491190540531957667156916187105976119554750868066658211999229085916556324750846490544879288976784)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8511596062155614295120453610820265052352314379211052454838700265819772207296566182004006865447973,9345982294349180539444063034521835777226571411437997681623389576964225293377492154889768070655017,15577653234929713199536579652267053,4697656369090224592450999868856516990135846962506789180502354974141964344141929893554929056055879241123867694,4697656369090224592448015625881206186456574047475650110115704937541989367560511355902346731452909672273652786,4337688096481496281373580616649371865846845117240014034305078161184473627599142374104484782518663581160963408603906157619,571203542558136671043725248171278273870938318858342989621617205118925340554041320538670447704823686081589,69726994941178792609183630680191858546014362672164142970779686321332133847598631631976326892802386998,571203542558136669054432302533036330933095885714230957642839468666128327210567157661320435789200200150072,571203542558136671043725248148661858405724491635841660822653148731265732652112076774121933843141113261113,4697656369090224592449507595590436451008777820420128010212423484493019731524085664587950065982604758195743802,571203542558136669054432302509515289784195499048558300420828545541874862890256169201483945793007611128891,4697656369090224592446523656171977731155845526931247085171820747588235645219442880726591109000529557942545468,4697656369090224592447518302644797304440142811454207151532124326382286830838986990108166157708314072888486973,522114914923080697940591692922957349983981250614687456265460111943282109625928695835771977336133483268285639172402243,529502791084904666620649706098934588713573056544179465368496136208453350298391171505430366085820438317472403245083718,1052791040309438629336049091837497339752568854298917170862211695054355040183331143554868611584629034560587,28337477643101929253969,38332820853848377894411594561647306397129282246955602688211065665478132271987441655698370993188429077016905624660,8190649961180111883701539756056299650138893034070338907265,8511596062154764362619818306141207601611110207401804240640862598767949830823783956277267343191245,571203542558079628563100018525828516440508464020972529613655187027338396494411003604801401445268263644367,8511587904561717532900382760628084260870400083410574265304252935503374128524947355553566428343507,6590936531638186056592364996107529522405231983341466995455145379081440331086616690849479901215885478913949350186634073668311396276563136890777767615441609534686,172635512227544772857685549328549094931379036216143040410769518242266298737602734656606884801041692185320862888521008698624158944,8511596062155614295120454825648948429511948131628254403363498464648338390129495001092689894681828,1408605182621595375806372610688027395117039612574909208842129082601440099649452544570350119307913933293560316241857431244009521529505050970402052,4697656369090224592447518302644797307200935709983767693745308005845901580526788308981799671777007625044077838,291097320541195612463205379433498409719867447885083103334532402386205862874967965368885058249400555269080804698967137508898483471,571203542558136666567694384986845212337847178646359483111142105348581632957552994056761253575948043922749,4679299420636255572522552401812235979471644087470976885646476127015580738517826730783245317724357759126842823,2572472061417623316374525446179152781305636918227598861339574079754804279107291493971188401986024084075255315529763761616,21073691127133170207740112455099619584953829415831739625939342201937531607254142007604834783954385840089457271073077974904277,2572472061417531545072912306400259285042339407012826299432614287400956965242621437021657998047087994722533628627493432797,1419779519067570676875822070221066417288285979629057381401633919349444385768964418941623633585475506520348410292172738449003868433886,173312929573678061142068123804369211290881441128113125925646494293542821829683351195389699332082650590398660738832125711983160804,76562286955308486979125764378802878687040073002500077008304844107832359624237868044760085886629162469,28684021986006209552169464022517402866978443559135774096026698336514509112197094072277356948949525653140641716845160665855362069311130321222695700178054605378268671]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 4473089596645207578820778194352080076335109184655751202333690361043204806739913544392571485382839112994811400914161641429052453472046677567204239929484649926405724166832797779507446113629345236783038187911640578106794877776624969674694038720738215068080579380071398907810054815533898140662181495859266851548515129140368146231653169925762562274637754712768750760477326362003014760660287801093644394456791905703043213914809765460413594903880870988593000351543957411996521240570375809827602702447058664451722519829063389178416130084970489266549757858661951842835945920228684274168098020932723917470744831558685452077644737800733993735447750400449162558486492939269561824656929255607586049205852686301315065073735180685577142943303413221676117656046089911976693241027294642664382825546678246857242044819200960114531717573014878887897846110371163550865139397480439383804372330449616608082496469169828434990476374590097045773243213315844415690116590376760764333263929683464646855049900206546145439044777763912090614685248655713681370407106139720896501610355481644854535372033857605808094339551186227080992354269841958975442058063940318417729890033206543440194587000620346897911280104171687544936364252397383393632383558372291635981553206362292545914257862148069968074906669710531012857717760509440461349409303389491401705560789933923803582414591393128642243379025532344390204621790158032369933988502034909101045850218450966582179498736895172685696876329413772249604551270564603854244358974473342689362937701990953632251303639018543419914481570341940051296372699760305468036977410286196698437859027980016754959995483976191167395254350802992828211398948050003002106296599734962727127987240021966146736930655446807617813455255828400206070038100523346492396247271032647195151384737614925403307190553435598006094839330475984790444977119210361791610312988670837891039284242761243293395933748490230496193786340066426201713890293206153057591642739562483797873227177194125910092681689811671647645134509241790775480846587341206047277317762334309469835689596042978813579506164951573983289765980429743005725817567771390070078112698193879586276788216191778368339746438356631042823010922277812305417190740297324930212714604576872303048144099416511885236664025887789860741256257472842649934127216140353852475652598082861888959731118874024131125394941421153722511607401913106700111720070809588331320329345440094058887613748895625833417870405557718891528713799878919791643671556451957793062951339209284560016578552025811966948793657212362041244896270455061406718159213608627534775612352902333522493457426136653983921870708748586679003790458972045882601457315241054307781892219114881328073295093032019798790089913967141647014903706028311403202587454001628688727961760467872461721404542409575803426608955392260961465460531776792732956806815309300587065639207616363667415427548083573398353782613159030172072217117301156713272877277098700226625613866123008530048267580588230940625440235853117042680)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1039013191181001509108864444944317286063794133990036297497963637769454269902662535636649619351,4753999269073766559479314788249,314022468434725911711019782649014734005271319370402518119045140437099092132731113801517987240049508550915913293082524,69726994941178792609183630677431038667790875014300853459412029899829356699782932655760577234567540637,571203542558136666567694384986845985414322797110698347532542681643255702352701535821168561781385434607518,38332820853852205816986905986317905462137614232756147465904499903570112712715328501346854536569238179988073721767,38332820853852205650104749275645889024115772243401448349586142396592543446411927481242608996041329186544780685305,10017395079522085725239178682453692947149516551367788642360509136583831757872890739300454504777044481095545819639962043282474821134474653573670089018781259914801690846172270191293971513167941975781375]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 458289470875125942513049286988521156531114460982280292000453054187095977677262102644500975323953838761531509690135722471029059523383882329666133300901998980521922409518153536061558583623614439582094386462648046593755580971435627158776478425049231240324334527059881318908354719757299077631896164116993487902971139741035662463285044531914754087310097320323535756680927967815074049037334335441295462106841920485321045518291319786309288974432061458972919202014097692343155745005260364498496391688795765424192513282957215611089196938998712063134705953567884580671110087639454114350095511283632248119350075323623210361481647735029468420544255678062666180447016763337998499038773316079185099347403591187934025205018977827086183777919786065811355181810181986564653103905296922598418054667284300722232045133282592672822812622287411194600149620801938456967283724293512116486916898531806631580078754667875421637861027737670347486578524134733485013530527180371569068956419985963108387012936492514089604943487035882745386201126097539653502325203222298835035122876470932245762308690399736203681568887832699103818422309799121166322861096286983870275469251329498810744044147115668141097940700585839169508907762924880385772930762682511971867249787630351806691581500019889580893027715090618833430564752480695312327183515940884283051756320626712384606004918245712190543313806802915641731814908378927656834427869900627286348486224758250370809815964939896041352699954686936027998365121717908045312650356879153628647300113317575726098801294555289905217406895612170988605891155242672537455003616734201343697862478992871348147759386443210091409327155058999095538938531687801275169709006919342213927680594600410867777876672305329022565888768341301506167431099197387796290306981067659154459216173481782442937401248088516552897142193241812633608799760104940715472298552957905785095834012101501917001650117463777759540135524217035151569236019234299130961334881556713367666900851059209244397262392187223056844318048035698263212445903516635944421269451367361610376553900862675460672120017606925459234191625159153403812265360382870593974557658630006575197598117872607936896154245399648615645399652219431238001423245200714988648643788992826092070170255176191394356046047313553572556671022861714549646523556141304963216717320881549406183317691764046141823263214281321676499545252865005395152598874251232566296872817948225769159873394590024238324679607231910920212167395157258599742827851727513626543201174062964051359707767242788856532472094545112647413325862649419539731873985875281360680683983441989018958507255385530386031208954429923486220795238094600268530208356097076232355534036288293890139194648243673812591943394268907828611166199350622262103959991061176003823735380832221183656809265998988376)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [126832664939087098279890679314491856208959244871830602721919389376154085555336985905836258]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 227 s16 12288 (Replay.Compact.unpack 227 12288 2562890169118379581194581659613773367006838705809915229610591803669905406042278682801393833768954072902401682963288449683193885095097538531173403665270691012918741075394914979063641823459358708755088769684697016407221440074712310023935352986814784933570459016607997161076549519048450696168795371356295405160825651624817415282059007873407404942456278806905755462958947760128058095089858901255801470381717018973027263755854344267424638614047830390339475088423410844498934959783648742426514958726618146228971384695949098902197887478185072342510147334677106898305777199467638058770726451658914564688594791815156860822756977002283531914118569534429870066808170231082083063475428068311562507597528813066948487974567882016614856873193045422517617841658613472641848970223920241408976372825726711544515011865694631531226104334106428814056714656771003705408012795865720975404696805723529938753577290351283527754745271830271169905836020130349200432811896710187192759171920732803028358132870443413398458689446644624827462344623064205448498188364430078715682775377781134363722708108465522753007958853792903506043732192573812574346078602980904159013302554171943190742102342636824373347273968370704595974955086223005847280)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228267031274010675236961915780026138902840781805165334308847624 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12514
  rw [show get s17 12514 = 62419173374090228267031274010675236961915780026138902840781805165334308847624 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228267031274010675236961915780026138902840781805165334308847624)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228267031274010675236961915780026138902840781805165334308847624 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228267031274010675236961915780026138902840781805165334308847624 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=73 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
