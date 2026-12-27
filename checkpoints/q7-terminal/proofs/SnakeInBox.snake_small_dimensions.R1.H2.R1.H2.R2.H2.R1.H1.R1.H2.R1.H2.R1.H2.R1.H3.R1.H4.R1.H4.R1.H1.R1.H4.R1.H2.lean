import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4399639) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)))) (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4276487) (.fork (leaf 4342023) (leaf 13745036271623))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 18143619719177)))) (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61028197326863) (leaf 4260111)) (.fork (leaf 4342031) (.fork (leaf 18143082831885) (leaf 18143082831881)))) (.fork (.fork (leaf 79715733987337) (leaf 26940249612303)) (.fork (leaf 79716807745551) (.fork (leaf 44532435656713) (leaf 79716807745545))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29139004465157) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 4325653) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 65426780774423) (leaf 18143619768341))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48930482233365) (leaf 48929945329673)) (.fork (leaf 48930482233353) (.fork (leaf 693292364427837482149534138376) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85216110813211))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85216110829595) (leaf 85218258313243)) (.fork (leaf 85218258542619) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 52229017165851)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 53330676293663) (leaf 18143888220177))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 713101823203226734181224775696) (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227361) (leaf 4292897)) (.fork (leaf 4325665) (.fork (leaf 4342049) (leaf 4374817)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 30239724199943) (.fork (leaf 56628540137479) (leaf 727958917284696619459446849542))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 727958917284696619459513999394) (leaf 31339772715047)) (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4358439) (.fork (leaf 22542605918217) (leaf 57727112241189))) (.fork (leaf 57727112241161) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4292907)))) (.fork (.fork (leaf 4358443) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4292909)) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 34637770743847)))) (.fork (.fork (leaf 25841409253391) (.fork (leaf 96210421899303) (leaf 61027123585067))) (.fork (leaf 96211495673899) (.fork (leaf 34637770711055) (leaf 61027123585063))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96211495673895) (leaf 96214717030447)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 35737416605713))) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339772813363) (leaf 4325683)) (.fork (leaf 4358451) (.fork (leaf 99509359501333) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4374837)))) (.fork (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65424633258023))) (.fork (leaf 65424633258007) (.fork (leaf 65425170161703) (leaf 767577834835439091427274178582))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 66528439902263)))) (.fork (.fork (leaf 4210999) (leaf 4358455)) (.fork (leaf 31339772813353) (.fork (leaf 31339772813337) (leaf 66524279136309))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 34638576115739)))) (.fork (.fork (leaf 67624193450011) (leaf 32439015923739)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738222026797))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (leaf 35738356211759) (.fork (leaf 35738356146207) (leaf 34638576148527))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326)) (.fork (leaf 787387293610801321311109234718) (.fork (leaf 4211007) (leaf 4325695)))) (.fork (.fork (leaf 4358463) (leaf 35738356228129)) (.fork (leaf 70922862583841) (.fork (leaf 792339658304644129070137147440) (leaf 4227393))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)))) (.fork (.fork (leaf 44535388905541) (leaf 51132995575877)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4309317))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342085) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151))) (.fork (leaf 807196751205662006868865245250) (.fork (leaf 44535523123271) (leaf 52232641437767))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211015) (leaf 48933166948361)) (.fork (leaf 57729259970569) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131))) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4211019))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292939) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (.fork (leaf 4227405) (leaf 4243789))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 4391245) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4391247) (.fork (leaf 44535523156041) (leaf 53331750412365)))) (.fork (.fork (leaf 44535523155985) (leaf 53331750412361)) (.fork (leaf 44535523123217) (.fork (leaf 53331750395977) (leaf 44535388905489))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750395921) (leaf 831958574674898568059919335440)) (.fork (leaf 4342097) (.fork (leaf 50033618231379) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 836910939368709852820780105746) (.fork (leaf 48934106603603) (leaf 4211027))) (.fork (leaf 4325715) (.fork (leaf 4391251) (leaf 841863304062557166928214392852))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 4325717)) (.fork (leaf 4342101) (.fork (leaf 4391253) (leaf 846815668756404478286534066198))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 48934106603593))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 119305132515401) (leaf 51133398278171))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 51133398294605)))) (.fork (.fork (leaf 68725718605909) (.fork (leaf 68725718605901) (leaf 68725987057741))) (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 52232909938767))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 866625127531766708720460480542) (leaf 866625127531766708720460546078)) (.fork (leaf 4211039) (.fork (leaf 53332690051105) (leaf 4366867)))) (.fork (.fork (leaf 124801751228515) (leaf 124802288115811)) (.fork (leaf 124802288148579) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 65427854876743))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56631493189671) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 891386950115555052973120356392) (leaf 4309353))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 58830516477995) (leaf 59930564993069)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 61030076637231))) (.fork (leaf 906244044492249402425136169006) (.fork (leaf 906244044492249402425136169038) (leaf 4211055))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260207) (leaf 4334095)) (.fork (leaf 67627952005219) (.fork (leaf 65428660183123) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 63228563054643)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159669) (leaf 68727329415221))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 70926889590901) (leaf 66528440377431))) (.fork (leaf 66528440377399) (.fork (leaf 66528440279127) (leaf 66528440279095))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440148023) (leaf 65428660084791)) (.fork (leaf 70927023808631) (.fork (leaf 70926621139049) (leaf 70926621139033)))) (.fork (.fork (leaf 70926621139001) (leaf 70926621024345)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827377979499) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023841403) (leaf 70926889607261)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525))) (.fork (leaf 4235779) (.fork (leaf 70927023841401) (leaf 70926889590881))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889590849) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 109412615250051) (leaf 92918464454791))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (leaf 970605443289509498214958530568)) (.fork (leaf 128106594902153) (.fork (leaf 4424073) (leaf 85221614641283))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4505999) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557349114944307220)) (.fork (leaf 4522389) (.fork (leaf 118209782145159) (leaf 1005262323854377006304043515926)))) (.fork (.fork (leaf 4407703) (leaf 4571543)) (.fork (leaf 87421711769627) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (.fork (leaf 87421577519247) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 124805778268291))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101717107876007) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 101716168335497) (leaf 128105521160359)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 103915460059181))) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (leaf 130303738880045) (.fork (leaf 131404458746023) (leaf 131403384938639))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96218475782191) (leaf 131404458745999)) (.fork (leaf 131404458745903) (.fork (leaf 131403384741935) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506031) (leaf 4571567)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241))) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132503030833297) (leaf 133603213631667)) (.fork (leaf 101717107974323) (.fork (leaf 101717107728439) (leaf 1084509830362486425114991837238)))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 106115691389111) (leaf 4407735))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 121] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 75, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288719541) (leaf 136901614297269)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 136901614297257)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (leaf 1089462194798065810292098662456) (.fork (leaf 4473273) (leaf 106115557187757))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 140200686117051)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551833775)) (.fork (leaf 140200551768223) (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 125908377215173) (leaf 117111478853765))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517)) (.fork (leaf 4473285) (.fork (leaf 118211393167559) (leaf 113812943986823)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 1124119076506712518494186946630))) (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 4407751))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 128107668971721) (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622460617) (leaf 132506789224649)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4587977)))) (.fork (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4407755) (leaf 4506059))) (.fork (leaf 4587979) (.fork (leaf 131406606491847) (leaf 131405532684431))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 4506063) (leaf 4538831))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (leaf 132505178595473) (.fork (leaf 132506252353741) (leaf 132505178579089))) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506252353681) (leaf 141303419248849)) (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 121510330671189)))) (.fork (.fork (leaf 123709890961621) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057491022557568614550) (leaf 123710025179351)) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509657))) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136904298930377))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 44] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1168690358493065901385463300184) (leaf 141303956119769)) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 139103322218709))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4522461) (.fork (leaf 4587997) (leaf 123710025195735))) (.fork (leaf 140202833862875) (.fork (leaf 123710025162959) (leaf 140202833862871))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 122610245099727)))) (.fork (.fork (leaf 140202699612375) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131407143526567) (leaf 127008828350631)) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 4424169) (leaf 4473321))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506089) (leaf 138004481728715)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 140203907735783) (leaf 140203907735759))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 141304358904047)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005287166179))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204310421719)) (.fork (leaf 140204310421687) (.fork (leaf 140204310192311) (leaf 141303956185305)))) (.fork (.fork (leaf 141303956054201) (.fork (leaf 136904835801273) (leaf 4497955))) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 140204578857083))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 108, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183)))) (.fork (.fork (leaf 141304358756543) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 140204310388959))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904033) (.fork (leaf 141304358904001) (leaf 141304358772929))) (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141303956250817))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033)))) (.fork (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))) (.fork (leaf 1581121) (.fork (leaf 1597507) (leaf 1613893))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (.fork (leaf 1990771) (leaf 2023543))) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 98416021889041) (.fork (leaf 137998441078801) (leaf 99517546799151)))) (.fork (.fork (leaf 138000454344751) (.fork (leaf 99517815234611) (leaf 117110135758901))) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 9663807499))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 24 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 24 25 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 11275427880) (leaf 11677319179)))) (.fork (.fork (leaf 12885426187) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750))))) :=
  ⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩,⟨(jointC h 4 1 35 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 105562780467216))))) :=
  ⟨⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (leaf 117657408552976) (.fork (leaf 10201751576) (leaf 11275493416))) (.fork (leaf 11678146606) (.fork (leaf 12215017526) (leaf 12886106176))))) :=
  ⟨⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 105563317338136))))) :=
  ⟨⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 19 0 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11678277678) (.fork (leaf 12215148598) (leaf 12885426211))))) :=
  ⟨⟨⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 35 0 (by decide)),⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 42 0 (by decide)),⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12886237248) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 95668786282536))))) :=
  ⟨⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩,⟨(jointC h 16 1 41 0 (by decide)),⟨(jointC h 16 0 42 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))))) :=
  ⟨⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩,⟨(jointC h 19 0 32 0 (by decide)),⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 38 0 (by decide)),⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206))))) :=
  ⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376)))) (.fork (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027))))) :=
  ⟨⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩,⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 2236427) (leaf 2236555))))) :=
  ⟨⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307))) (.fork (leaf 2727947) (.fork (leaf 2744331) (leaf 3088395))))) :=
  ⟨⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 21 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩,⟨(endpointC h 4 0 37 0 (by decide)),⟨(endpointC h 4 0 38 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121163) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3481739) (leaf 3678219)))) (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3793035) (.fork (leaf 3940491) (leaf 4071435))))) :=
  ⟨⟨⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 1 38 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071563) (leaf 19932512272)) (.fork (leaf 20200947728) (.fork (leaf 20737818640) (leaf 21543125008)))) (.fork (.fork (leaf 22079995920) (.fork (leaf 22885302288) (leaf 25301221392))) (.fork (leaf 25569656848) (.fork (leaf 28925100048) (leaf 30133059600))))) :=
  ⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 21 0 (by decide)),⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 35 0 (by decide)),⟨(endpointC h 7 0 41 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩,⟨(endpointC h 7 0 61 0 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 2236563) (.fork (leaf 2302099) (leaf 2433171)))) (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2547859) (.fork (leaf 2629779) (leaf 2793619))))) :=
  ⟨⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 26 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3481747) (leaf 3596435)))) (.fork (.fork (leaf 3678355) (.fork (leaf 3858579) (leaf 3940499))) (.fork (leaf 4071571) (.fork (leaf 18321965080) (leaf 19932577816))))) :=
  ⟨⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20201013272) (leaf 20335231000)) (.fork (leaf 20737884184) (.fork (leaf 21543190552) (leaf 22080061464)))) (.fork (.fork (leaf 22348496920) (leaf 22482714648)) (.fork (leaf 23019585560) (.fork (leaf 25301286936) (leaf 25569722392))))) :=
  ⟨⟨⟨(endpointC h 11 0 21 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 25 0 (by decide)),⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 37 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩,⟨(endpointC h 11 0 42 0 (by decide)),⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26911899672) (leaf 28522512408)) (.fork (leaf 28925165592) (.fork (leaf 30133125144) (leaf 31072649240)))) (.fork (.fork (leaf 32280608792) (.fork (leaf 33354350616) (leaf 34293874712))) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2433059))))) :=
  ⟨⟨⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩,⟨(endpointC h 11 0 22 1 (by decide)),⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 47 1 (by decide)),⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (.fork (leaf 3088419) (leaf 3121187))))) :=
  ⟨⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121315) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3481763) (leaf 3530915)))) (.fork (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3940515))) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322096168))))) :=
  ⟨⟨⟨(endpointC h 16 1 61 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 31 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩,⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932708904) (leaf 20335362088)) (.fork (leaf 21543321640) (.fork (leaf 22080192552) (leaf 22348628008)))) (.fork (.fork (leaf 22482845736) (leaf 22885498920)) (.fork (leaf 25301418024) (.fork (leaf 25569853480) (leaf 26912030760))))) :=
  ⟨⟨⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 38 0 (by decide)),(endpointC h 19 0 41 0 (by decide))⟩,⟨(endpointC h 19 0 59 0 (by decide)),⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133256232) (leaf 31072780328)) (.fork (leaf 31609651240) (.fork (leaf 32280739880) (leaf 33354481704)))) (.fork (.fork (leaf 34294005800) (.fork (leaf 18322145326) (leaf 19932758062))) (.fork (leaf 20738064430) (.fork (leaf 21543370798) (leaf 22080241710))))) :=
  ⟨⟨⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 38 1 (by decide))⟩,⟨(endpointC h 19 0 42 1 (by decide)),⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 62 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩,⟨(endpointC h 22 0 25 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22348677166) (leaf 25301467182)) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 28522692654)))) (.fork (.fork (leaf 30133305390) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 18322210870) (leaf 19932823606))))) :=
  ⟨⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 61 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22348742710) (.fork (leaf 25301532726) (leaf 26912145462)))) (.fork (.fork (leaf 28522758198) (.fork (leaf 28925411382) (leaf 30133370934))) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 17516986432))))) :=
  ⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 37 0 (by decide)),⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 19 1 (by decide)),⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩,⟨(endpointC h 26 0 47 1 (by decide)),⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17651204160) (leaf 18322292800)) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 20201340992)))) (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640))))) :=
  ⟨⟨⟨(endpointC h 31 0 2 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 11 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 26912227392)))) (.fork (.fork (leaf 28522840128) (.fork (leaf 28925493312) (leaf 30133452864))) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 32280936512))))) :=
  ⟨⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 19 1 (by decide)),⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩,⟨(endpointC h 31 0 35 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354678336) (leaf 34294202432)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091)))) (.fork (.fork (leaf 2433219) (leaf 2531395)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235))))) :=
  ⟨⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 62 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 2744387) (.fork (leaf 2793539) (leaf 2809923)))) (.fork (.fork (leaf 3088451) (.fork (leaf 3121347) (leaf 3285059))) (.fork (leaf 3285187) (.fork (leaf 3481795) (leaf 3530819))))) :=
  ⟨⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 1 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530947) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3793091)))) (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 18322358344))))) :=
  ⟨⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859229256) (leaf 19932971080)) (.fork (leaf 20201406536) (.fork (leaf 20335624264) (leaf 20738277448)))) (.fork (.fork (leaf 21543583816) (.fork (leaf 22080454728) (leaf 22348890184))) (.fork (leaf 22483107912) (.fork (leaf 25301680200) (leaf 25570115656))))) :=
  ⟨⟨⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 21 0 (by decide)),⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 31 0 (by decide)),⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 37 0 (by decide))⟩⟩,⟨(endpointC h 35 0 38 0 (by decide)),⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 28925558856) (.fork (leaf 30133518408) (leaf 32281002056)))) (.fork (.fork (leaf 33354743880) (leaf 18322407502)) (.fork (leaf 18859278414) (.fork (leaf 19933020238) (leaf 20201455694))))) :=
  ⟨⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 11 0 (by decide)),⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335673422) (leaf 20738326606)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 22348939342)))) (.fork (.fork (leaf 22885810254) (.fork (leaf 25301729358) (leaf 25570164814))) (.fork (leaf 26912342094) (.fork (leaf 28925608014) (leaf 30133567566))))) :=
  ⟨⟨⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 41 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132)))) (.fork (.fork (leaf 22080553044) (.fork (leaf 25301778516) (leaf 26912391252))) (.fork (leaf 28523003988) (.fork (leaf 30133616724) (leaf 31073140820))))) :=
  ⟨⟨⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 35 0 (by decide)),⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩,⟨(endpointC h 41 0 19 1 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 34294366292) (.fork (leaf 18322473046) (leaf 19933085782)))) (.fork (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 26912407638))) (.fork (leaf 30133633110) (.fork (leaf 32281116758) (leaf 33354858582))))) :=
  ⟨⟨⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 62 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 12645390409731)))))) (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)))) (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4276487) (.fork (leaf 4342023) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 18143619719177)))) (.fork (.fork (leaf 57729259741193) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)))))) (.fork (.fork (.fork (.fork (leaf 61028197326863) (leaf 4260111)) (.fork (leaf 4342031) (.fork (leaf 18143082831885) (leaf 18143082831881)))) (.fork (.fork (leaf 79715733987337) (leaf 26940249612303)) (.fork (leaf 79716807745551) (.fork (leaf 44532435656713) (leaf 79716807745545))))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29139004465157) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 4325653) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 65426780774423) (leaf 18143619768341))))) (.fork (.fork (.fork (leaf 48930482233365) (leaf 48929945329673)) (.fork (leaf 48930482233353) (.fork (leaf 693292364427837482149534138376) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85216110813211)))))) (.fork (.fork (.fork (.fork (leaf 85216110829595) (leaf 85218258313243)) (.fork (leaf 85218258542619) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811))))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 52229017165851)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 53330676293663) (leaf 18143888220177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 713101823203226734181224775696) (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160))))) (.fork (.fork (.fork (leaf 4227361) (leaf 4292897)) (.fork (leaf 4325665) (.fork (leaf 4342049) (leaf 4374817)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))))) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 30239724199943) (.fork (leaf 56628540137479) (leaf 727958917284696619459446849542))))) (.fork (.fork (.fork (leaf 727958917284696619459513999394) (leaf 31339772715047)) (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4358439) (.fork (leaf 22542605918217) (leaf 57727112241189))) (.fork (leaf 57727112241161) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))) (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4292907)))) (.fork (.fork (leaf 4358443) (.fork (leaf 95111044505643) (leaf 95110776053797))) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))))) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))))) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4292909)) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 34637770743847)))) (.fork (.fork (leaf 25841409253391) (.fork (leaf 96210421899303) (leaf 61027123585067))) (.fork (leaf 96211495673899) (.fork (leaf 34637770711055) (leaf 61027123585063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 96214717030447)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 35737416605713))) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)))))) (.fork (.fork (.fork (.fork (leaf 31339772813363) (leaf 4325683)) (.fork (leaf 4358451) (.fork (leaf 99509359501333) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4374837)))) (.fork (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65424633258023))) (.fork (leaf 65424633258007) (.fork (leaf 65425170161703) (leaf 767577834835439091427274178582)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 66528439902263)))) (.fork (.fork (leaf 4210999) (leaf 4358455)) (.fork (leaf 31339772813353) (.fork (leaf 31339772813337) (leaf 66524279136309))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 34638576115739)))) (.fork (.fork (leaf 67624193450011) (leaf 32439015923739)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 35738222026797))))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (leaf 35738356211759) (.fork (leaf 35738356146207) (leaf 34638576148527))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326)) (.fork (leaf 787387293610801321311109234718) (.fork (leaf 4211007) (leaf 4325695)))) (.fork (.fork (leaf 4358463) (leaf 35738356228129)) (.fork (leaf 70922862583841) (.fork (leaf 792339658304644129070137147440) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)))) (.fork (.fork (leaf 44535388905541) (leaf 51132995575877)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4309317))))) (.fork (.fork (.fork (leaf 4342085) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151))) (.fork (leaf 807196751205662006868865245250) (.fork (leaf 44535523123271) (leaf 52232641437767)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 48933166948361)) (.fork (leaf 57729259970569) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (.fork (leaf 50033081294923) (leaf 58829174317131))) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 4391245) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4391247) (.fork (leaf 44535523156041) (leaf 53331750412365)))) (.fork (.fork (leaf 44535523155985) (leaf 53331750412361)) (.fork (leaf 44535523123217) (.fork (leaf 53331750395977) (leaf 44535388905489))))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 831958574674898568059919335440)) (.fork (leaf 4342097) (.fork (leaf 50033618231379) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 836910939368709852820780105746) (.fork (leaf 48934106603603) (leaf 4211027))) (.fork (leaf 4325715) (.fork (leaf 4391251) (leaf 841863304062557166928214392852)))))) (.fork (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 4325717)) (.fork (leaf 4342101) (.fork (leaf 4391253) (leaf 846815668756404478286534066198))))) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 66528440164439) (.fork (leaf 4211031) (leaf 48934106603593))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 119305132515401) (leaf 51133398278171))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 51133398294605)))) (.fork (.fork (leaf 68725718605909) (.fork (leaf 68725718605901) (leaf 68725987057741))) (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 52232909938767)))))) (.fork (.fork (.fork (.fork (leaf 866625127531766708720460480542) (leaf 866625127531766708720460546078)) (.fork (leaf 4211039) (.fork (leaf 53332690051105) (leaf 4366867)))) (.fork (.fork (leaf 124801751228515) (leaf 124802288115811)) (.fork (leaf 124802288148579) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 65427854876743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 891386950115555052973120356392) (leaf 4309353))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 58830516477995) (leaf 59930564993069)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 61030076637231))) (.fork (leaf 906244044492249402425136169006) (.fork (leaf 906244044492249402425136169038) (leaf 4211055)))))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4334095)) (.fork (leaf 67627952005219) (.fork (leaf 65428660183123) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 63228563054643)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159669) (leaf 68727329415221))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 70926889590901) (leaf 66528440377431))) (.fork (leaf 66528440377399) (.fork (leaf 66528440279127) (leaf 66528440279095))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 65428660084791)) (.fork (leaf 70927023808631) (.fork (leaf 70926621139049) (leaf 70926621139033)))) (.fork (.fork (leaf 70926621139001) (leaf 70926621024345)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507)))))) (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))))) (.fork (.fork (.fork (leaf 70927023841403) (leaf 70926889607261)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525))) (.fork (leaf 4235779) (.fork (leaf 70927023841401) (leaf 70926889590881))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 109412615250051) (leaf 92918464454791)))))) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (leaf 970605443289509498214958530568)) (.fork (leaf 128106594902153) (.fork (leaf 4424073) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 985462536780692576485103419406) (leaf 985452865374135659451705769998)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4505999) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557349114944307220)) (.fork (leaf 4522389) (.fork (leaf 118209782145159) (leaf 1005262323854377006304043515926)))) (.fork (.fork (leaf 4407703) (leaf 4571543)) (.fork (leaf 87421711769627) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4571547) (.fork (leaf 87421577519247) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 124805778268291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734))))) (.fork (.fork (.fork (leaf 101717107876007) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 101716168335497) (leaf 128105521160359)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 103915460059181))) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (leaf 130303738880045) (.fork (leaf 131404458746023) (leaf 131403384938639))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96218475782191) (leaf 131404458745999)) (.fork (leaf 131404458745903) (.fork (leaf 131403384741935) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4506031) (leaf 4571567)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241))) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917)))))) (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 133603213631667)) (.fork (leaf 101717107974323) (.fork (leaf 101717107728439) (leaf 1084509830362486425114991837238)))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)) (.fork (leaf 1084509830362490931464203583542) (.fork (leaf 106115691389111) (leaf 4407735))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 136901614297269)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 136901614297257)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (leaf 1089462194798065810292098662456) (.fork (leaf 4473273) (leaf 106115557187757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 140200686117051)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551833775)) (.fork (leaf 140200551768223) (.fork (leaf 141304358510783) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517)) (.fork (leaf 4473285) (.fork (leaf 118211393167559) (leaf 113812943986823)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 1124119076506712518494186946630))) (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 4407751)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 128107668971721) (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 123709622460617) (leaf 132506789224649)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4587977)))) (.fork (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4407755) (leaf 4506059))) (.fork (leaf 4587979) (.fork (leaf 131406606491847) (leaf 131405532684431)))))) (.fork (.fork (.fork (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 4506063) (leaf 4538831))))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (leaf 132505178595473) (.fork (leaf 132506252353741) (leaf 132505178579089))) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 141303419248849)) (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 121510330671189)))) (.fork (.fork (leaf 123709890961621) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486))))) (.fork (.fork (.fork (leaf 1163737994057491022557568614550) (leaf 123710025179351)) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509657))) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 1168690358493065901385463300184) (leaf 141303956119769)) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4522461) (.fork (leaf 4587997) (leaf 123710025195735))) (.fork (leaf 140202833862875) (.fork (leaf 123710025162959) (leaf 140202833862871))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 122610245099727)))) (.fork (.fork (leaf 140202699612375) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960))))) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 127008828350631)) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 4424169) (leaf 4473321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 138004481728715)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 140203907735783) (leaf 140203907735759))))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 141304358904047)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204310421719)) (.fork (leaf 140204310421687) (.fork (leaf 140204310192311) (leaf 141303956185305)))) (.fork (.fork (leaf 141303956054201) (.fork (leaf 136904835801273) (leaf 4497955))) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 140204578857083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183)))) (.fork (.fork (leaf 141304358756543) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 140204310388959))))) (.fork (.fork (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904033) (.fork (leaf 141304358904001) (leaf 141304358772929))) (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141303956250817)))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033)))) (.fork (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))) (.fork (leaf 1581121) (.fork (leaf 1597507) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (.fork (leaf 1990771) (leaf 2023543))) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 98416021889041) (.fork (leaf 137998441078801) (leaf 99517546799151)))) (.fork (.fork (leaf 138000454344751) (.fork (leaf 99517815234611) (leaf 117110135758901))) (.fork (leaf 138000856997941) (.fork (leaf 138000991215671) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 11275427880) (leaf 11677319179)))) (.fork (.fork (leaf 12885426187) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (leaf 117657408552976) (.fork (leaf 10201751576) (leaf 11275493416))) (.fork (leaf 11678146606) (.fork (leaf 12215017526) (leaf 12886106176)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 105563317338136))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11678277678) (.fork (leaf 12215148598) (leaf 12885426211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12886237248) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376)))) (.fork (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 2236427) (leaf 2236555))))) (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307))) (.fork (leaf 2727947) (.fork (leaf 2744331) (leaf 3088395)))))) (.fork (.fork (.fork (.fork (leaf 3121163) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3481739) (leaf 3678219)))) (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3793035) (.fork (leaf 3940491) (leaf 4071435))))) (.fork (.fork (.fork (leaf 4071563) (leaf 19932512272)) (.fork (leaf 20200947728) (.fork (leaf 20737818640) (leaf 21543125008)))) (.fork (.fork (leaf 22079995920) (.fork (leaf 22885302288) (leaf 25301221392))) (.fork (leaf 25569656848) (.fork (leaf 28925100048) (leaf 30133059600))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 2236563) (.fork (leaf 2302099) (leaf 2433171)))) (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2547859) (.fork (leaf 2629779) (leaf 2793619))))) (.fork (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3285139) (.fork (leaf 3481747) (leaf 3596435)))) (.fork (.fork (leaf 3678355) (.fork (leaf 3858579) (leaf 3940499))) (.fork (leaf 4071571) (.fork (leaf 18321965080) (leaf 19932577816)))))) (.fork (.fork (.fork (.fork (leaf 20201013272) (leaf 20335231000)) (.fork (leaf 20737884184) (.fork (leaf 21543190552) (leaf 22080061464)))) (.fork (.fork (leaf 22348496920) (leaf 22482714648)) (.fork (leaf 23019585560) (.fork (leaf 25301286936) (leaf 25569722392))))) (.fork (.fork (.fork (leaf 26911899672) (leaf 28522512408)) (.fork (leaf 28925165592) (.fork (leaf 30133125144) (leaf 31072649240)))) (.fork (.fork (leaf 32280608792) (.fork (leaf 33354350616) (leaf 34293874712))) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2433059))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (.fork (leaf 3088419) (leaf 3121187))))) (.fork (.fork (.fork (leaf 3121315) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3481763) (leaf 3530915)))) (.fork (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3940515))) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322096168)))))) (.fork (.fork (.fork (.fork (leaf 19932708904) (leaf 20335362088)) (.fork (leaf 21543321640) (.fork (leaf 22080192552) (leaf 22348628008)))) (.fork (.fork (leaf 22482845736) (leaf 22885498920)) (.fork (leaf 25301418024) (.fork (leaf 25569853480) (leaf 26912030760))))) (.fork (.fork (.fork (leaf 30133256232) (leaf 31072780328)) (.fork (leaf 31609651240) (.fork (leaf 32280739880) (leaf 33354481704)))) (.fork (.fork (leaf 34294005800) (.fork (leaf 18322145326) (leaf 19932758062))) (.fork (leaf 20738064430) (.fork (leaf 21543370798) (leaf 22080241710))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22348677166) (leaf 25301467182)) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 28522692654)))) (.fork (.fork (leaf 30133305390) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 18322210870) (leaf 19932823606))))) (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22348742710) (.fork (leaf 25301532726) (leaf 26912145462)))) (.fork (.fork (leaf 28522758198) (.fork (leaf 28925411382) (leaf 30133370934))) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 17516986432)))))) (.fork (.fork (.fork (.fork (leaf 17651204160) (leaf 18322292800)) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 20201340992)))) (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640))))) (.fork (.fork (.fork (leaf 22483042368) (leaf 22885695552)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 26912227392)))) (.fork (.fork (leaf 28522840128) (.fork (leaf 28925493312) (leaf 30133452864))) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 32280936512)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33354678336) (leaf 34294202432)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091)))) (.fork (.fork (leaf 2433219) (leaf 2531395)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235))))) (.fork (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 2744387) (.fork (leaf 2793539) (leaf 2809923)))) (.fork (.fork (leaf 3088451) (.fork (leaf 3121347) (leaf 3285059))) (.fork (leaf 3285187) (.fork (leaf 3481795) (leaf 3530819)))))) (.fork (.fork (.fork (.fork (leaf 3530947) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3793091)))) (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 18322358344))))) (.fork (.fork (.fork (leaf 18859229256) (leaf 19932971080)) (.fork (leaf 20201406536) (.fork (leaf 20335624264) (leaf 20738277448)))) (.fork (.fork (leaf 21543583816) (.fork (leaf 22080454728) (leaf 22348890184))) (.fork (leaf 22483107912) (.fork (leaf 25301680200) (leaf 25570115656))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 28925558856) (.fork (leaf 30133518408) (leaf 32281002056)))) (.fork (.fork (leaf 33354743880) (leaf 18322407502)) (.fork (leaf 18859278414) (.fork (leaf 19933020238) (leaf 20201455694))))) (.fork (.fork (.fork (leaf 20335673422) (leaf 20738326606)) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 22348939342)))) (.fork (.fork (leaf 22885810254) (.fork (leaf 25301729358) (leaf 25570164814))) (.fork (leaf 26912342094) (.fork (leaf 28925608014) (leaf 30133567566)))))) (.fork (.fork (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132)))) (.fork (.fork (leaf 22080553044) (.fork (leaf 25301778516) (leaf 26912391252))) (.fork (leaf 28523003988) (.fork (leaf 30133616724) (leaf 31073140820))))) (.fork (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 34294366292) (.fork (leaf 18322473046) (leaf 19933085782)))) (.fork (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 26912407638))) (.fork (leaf 30133633110) (.fork (leaf 32281116758) (leaf 33354858582))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,329669314667782341886561420658827857922,249914984625692740376979467474434691075,2436488464164506157716462047239,186104251986542214890497126556064026632,186104251986542214742887145169368649737,51226667683527035787127727552567196618490045762273916980826155,26611551472501694385986224773140551,170161711646017024453073155569078505544,20690494333762205640413192758431820,297767842154853557047076814216054706263,297767274722768138766811949657262919822,20771574467875787060727238515757199,43974660955555465882030788471492752,204715715923834479875035254791665914003,2795589178279578608743152335584827031729545696354209435800,43567507215594198805125342282715290,252573765135816230549585931142220648603,42512821916204311943080085215842460,38944762048520955777485351886524581,30830520495764038548345119040770245,180786690887057399296261342489443832007,225985959915699185630443369616426799330,252573765106100831984798803976665862401,32886730854116157514563312765433374896712696566021,4496476306026850073976747790598,329669314529127012267222960764056244487,225985959915699185630443349819848954120,2177945403340812686520137377560824216293641,227315350190570389196951915106518372618,180786690887054981592196065821307703565,200728924847805014869292762748299022616,3437789811859886343368130829728216667626298452473012673320211822580100,36348613619248819020206102291976584,204715716399240931661029344854877540746,13738239170499473369203402596375472641592136075,43567269502090665129625028923593101,196739373710084838569004015051107209615,4753999269073820604872522731920,22717804196366732980586532435136914,281811994949073091083036218040371122579,34400878286054996355003299541553558,140940972439,145237709208,110339658138,297766625527204496884829708158133866907,281815159004971260743622292214492959133,252573765135816230549585931148931764638,24989711405599679413259709092336032,42269670743487100654289191162679715,2951377208353343733151826252197,149531234726,129667010983,139865002408,133428187562,3347527697054309484932488565163,129667797421,281811264772426257750606996552715342255,142013272496,42918648374063510722972253082227122,101030090274871637800221066389944144307,3288099320137791868688260272564,3288099321908733349556975440309,1484759985806680735895459857299617038740705919328588215,3723878398533872701730916635066,3268289863133344097525284803003,1393966071032206892330924618769496099525053,126832361337785325535007652316611718083745580322398555088623482647348524936721082345591252,2341300881777161219535163002824500014649813,15482428915670271888596130400982799379759199077814469629144558295973388755094236041686,187405197771446109934424549,212692057483891333409445156183183167974,2206991148294064896001969964121238533673771585601999573479,230706942156013769698512089105021900460502094153602922640094071714836846645749,22433889176317415690742,230706942156013775122712680075757134277441291908155707819421266329327312998905,1039011698725610206357723592926455726351309232726182465190239446142544472505994918639986708991]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1267487378481559377249221790084797934909293378850024372536313816848482935951230329561377150060548913627526276910637014841586010728269945511487156787840521388693869008565571651448364147961618718190130283978766720162526454637495116861612572145101611591828854245648753821874516066471942334453708138447143535495504195314465527600151442645668044313096518613425222983736567424600198652384052364956175587539177066019411056073999331372646286597644859396104968656163539312272390168995394838154261673141996047149211236725134285264873990883596755564148429176231147961853674908190711569637754981860596494981648779925803786920827985195255426700155750067617979737405689306616839189173923173338088613851971941403791098806921189961204648272508323325327232602900560524191119514556889494272357405628343016302484689363769036667102399812199521710146571858731073253963444153341674219332859323309959189569097931716129923703918159241812053676767700991415149764812710310074425073766625276188813909718059439391448989298925743738649495897752576707571131120217716850517911982454195320602067015443737999072219797575840003100262645446047664050005347551009657336100198076079205685403315363547686108920668705345709776962520082707271351611433629414643929243724612478059431269728050310660497571957033678194513411448868577764981633673450781287994274226870015445536067484941033980289904588450074985294319317156048832583840247707916969420143614965562690692157335546405627587463368923045411212954564654032421879644424016178671763279323420194488752069499875813916613679042239681361556196808671466179744862695524596809001122659249479683904235157285077637933814746081903269406004616693571793298931238695741959383408255692989206454168426976612441042250443309658732425960143178758049261118217830711545877601727258640758780557700189712741809389188532633774328950631016903555017811125590819214420147665931697840979643122937391722891459601552634313372532053653477693926728751742428975565790615856583399802818670175861884930371081360717983284150274634772575123687871730801105515277560010227412266527474645972605999867609520403385336922160530141100731772162091786049027699528477334842571717505762959970675754504050339279525668358902172671465847907429955703640618334751537071855854103090676518052874474136003382839405196475545761339256967280938952143075916692472143319611273137099639589264467425269976778876785032684288309788688223335497922999776116950552651198455093958882442872019890414799928216474096213711486591424366696136245390731157027132227649335222705172189029884299994237386724251684386006194458927799956097404490324248480946710123491960992571742864920205294145755421008698146122148091370276874461723477184725415521119529023569829754820772978231774882995102111134266989931425412207479693409111814317446731621579956613866604670470182963746290248124699766273096053244218244615950156431510863959674540257846131959533604270188856871504505575030582547031348413422909394627008200526031298461470822140299294861463244857164821375109842817069456740209469064210734793087584569936256546886506381138913667700152808241532708106761345645799016703930116352893169007900360854)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [212692057483959033993285395959386706489,168166896007538530054252413313636373064,28162468524904025283477388002745031846700807697881440487747590280803553877,220668398984603230484223859161219600999,3437789811859395905878918540409431263974235244822939041335414107181675,170160738040838446568459869802175402705,249914984595977343288003923809345999640,265862476112590165051119559366939251501,51428270719529638151041183442543408423900579098122907793789787,1644360053834124851057981014944967000494985,28162508964824026426275867118789431849617209538482172242903353170158719898,11285489353470098928292351937118132323885028255,35537218124943994551041024373494690,196739374185455023761037313553412002724,24016036828635119678110564402598822,220668398816224041590374481765507568551,291377246233559236965602220,329669314667782341296265542130132849582,2177964678688214697677821434983189379027887,30831758551861236223853474155991984,230707273439838415645573885973303289757721817640301548741799177857183677191091,164836198801978249236536777690477925301,34401264525765547754731697400452027,8511596061658291043842236580378368518924911510052851275503027931080331306551630884380588026663885,1889953984019156300968541273893300549695257130108782033186198213200294276076704726,1043089252548188565239546230469561562240289457571482080821298096532203294930827432331186312184,15482503037084928417534290115733918103103546409851142415861347852975688548622029558783]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 84158407621253922275913188988645410779408844930444126859513549879838292228673754723470823618934695280974672407504454485175582901732862895545378857988049576428718598733992341236596509249446456615419196684882045787706036763912561972840323749877720417782916499940078292553047179052196347290900807086818136218166900747761198658293782168365517362775522387950070957025303537210197749544986429040974159509709713893035178209991332185849538645586355527850450732185299603645772922250359946804034284605083950358748465284168283180353723778828242864172285979698505074988858556686572010923208734758995865080043166853522184062812779377723828595083304292427646586929097656260587394001387800573043688385462388965653780430099653071983252686018223646441028236130125715191325765201090223771976677407518387331667628128334538963933830010318259938605682468220534651401685930409349978500617896320036208132199431382897762010240878430521392805570360905232416067978435406429882998037123916975692959213137470593755265439753309165495842860712059737325228177996079534785103329622449399887158363871896037256635103135456602656603094213477570715739568526965315271903516528202208107719060341939831462951011397207256776451554681416691894781989733642142970893677790145243922190633878014552111843774263600601824200742964642119038391321436730025056432515092415066599592271427117489257937520625569162186202122815994617098732930590084658574328515885381956816377966100677677856884905905929554064001675316485641952653699542409803074930538853558991089284848566770263578521520206895395171239002304847947398603865159990571824757990132627095047520619136633440668756416645378916585379697221359872908637609375294678726142739715094780501745626984369359272657245237237699750472855051819691728230362332728845807070822388222640232703869984458014544201429990374444436595310143232369747921097325154025208884113230698710624646108106175198429720369328064183693485575511101626193268432353110109107581316714842621945183967397360395843998628565609288940056159035610038842013573749207239748245993827866859854267444431888151472943046148897500664457683581454474916187062900753083338722678965345701537482595692191719457405121984706876947882750536997249919484569751122519143341430929312702905435162162649155289198685687861940355813253326253538690025559409540505280422002794428822399680691927046065649360146367889884825242582624607321169466444422490058184945261222365600918980992963615432600834626248375415655072477565119845839024245647003790218821512285569279547644178181574492492880080781233277305333966843037171857330291805732674228930531447190897852184540579451410501584344293087121729867097267889873767681541425746295475087808257220519544928892563652058263168278684204436659676370066539669589395081659458668240622205969311785425164103632095153717802179851067046824460260994624873368439714356071151975530280275042212210344688795609652146998973490714335390914419980017104327764084432135232165769117764)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [265862476172014914599720371987679810560,2341300876828104719811334990829858818790409,43162096766047774152942870219265034,220668398816224042328298307708143408149,30507200398628662128219472053146659,2177966007916359039027399922791764577490154,2341300877964058310528334680080217579885803,43242750948432238402841872903017710,66265298808847388579056,297767842768886324823232586211785708785,30830530399284353119650688324736242,285804709538530755002259443106014762229,34400789148326948323602013210514678,4199373111202938668743448073463,200934070012590888359717714415147744004763365709362035368130931356060351352815514221679864,203918009431049608212730897617057464897973032804959796385170247141236700073029415652594938,191982251757214728800678182907759172062510493041587903984229754867215051897774280870499579,265862476172014914599720371986606068988,1807715523102507354753419736745119616374014,297767842154862020708585894520412968192,38944762048520955705410162441327874,38332820838173992688504095095504229249880812436570675646028048464872253106117457216510189024339056384026703074564,32454242362093741088905258800256267,2911758290802637286683556648204,25962752089563983969351706162402575,571203542324513087995411382548574048700444048557588672687948487046773355583185769622568406574293593396497,40242836246231324739646833957541138,148459853075,36348465030176330186136438178845973,297767761025218770251015761027040023832,69726994908578258965887068188239551955203603657810862286455884821419789275559318260326426092564944154,36348603640774365979220955191317788,93546855044296985752375589306506166842485406995744,4536095224758220198756466627873,220668398816242175477704749797530277154,41657524977320113908159717963498964063937754141990,32453915510862602248077773164221736,42594189297145527381072347183256874,34401314102605517420796239815284018,221997789091095246189918729580568843571,3451292824668455969017362120748805476625872713153508282378938191975747,1897368297448002405897777984305354103803177596496139014025642245101174862694323527,1312278361954264338717196443522416666481996,187428449716929395677151671755729081678,24015016763624158979734246875469137,127618220568187833417452039377167062356,4575714140242945341170752361813,38944762012252738377101318684677462,15482428928336687865829825840662053743146255826459786070687271815833747665761774114173,329669314529129430118844100839923422591,1484751216796856746488319447382238405419644354066552197,14808849185206517934039650876789580466521249159,308309292158608256831067528,277024525183288244609248547340865535719688494827934363666549094915945325886917488086652297,329669314529127012267078770800868201866,44542568424457712653901311507502476,19310735824332138836455026089268622,319034273459795795980652983019463775632,111667484381026326074902016743526929813,329669314667782341886975683652945974679,329669314529127007691781828566540883352,23447356888771741744569669006988699,478950532729006328413018994343735838682428207727449502,41945152189828673927506035142104479,23071653673477428657185445275283096862716728458637465647161574676902203919153733178794,160190229542621812932054165234733815213,1312278361954264374985414132136823335687601,308311653630080067805386162,220668399459952862018772237913366631860,220668399459952862018772237907192354230,24649501524097956743606453636510119808939155184265522101501762501224965255421825684919,24016036850396227171037260188620217,2733473160643470340087429076410,204715715923870748239973569215937516988,9318476884964324851664389384741522083027830441895981946304,30830976061325863755319075577107907,26616167211677565670782511354718554829355891454440374968432260023916959196,40242826342711010456606833787803102,111667484549423649446197269157554427361,200727545010060170946699873308924909026,5689198197835837794447486268517382009913249001548968039920,200727545010068633427437175704557557234,273045939292009951472005489355690968998884845621555581927025383100800049910817221082387956,170155869668251019964563625116552664566,737246709868750562452020250820216974100185243356877592690220799484,30830530399284353119650679734310398,38944762048520955705427756506420735]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1296127029972852484995087471335529846237926826306028869490192324005113544818847713066431033574412699848959675100817865531699548602047897790388702916012294191884693655723275341951922701906228401920083316716181772573402470248686074122588863871671768389108346030218205020060590117467092901391167300744633047433000203402088031631131893890116001313445964237375292799433301016745494979598730154412526690300896963833246833211471738356140293577281174656444192739813234758518966866591092117022976594097600293361618206201488362607851331071418313245348055669778012954927533714292770607439062765201883186842580365756930818817365221161656207902886357387297021697088568855199368071410465584492107786631557461772949004086202028648417354298615414518329165918208955307059316750050107173990229622396488205250123466463945476736775963282128265916285421014145671776215040192336822284003653995323100493823361796601114206974001377488238682707688670544411966415556897079305582034205331487546405651317030837699884745260021361397391591746848471203034732943289343170199333815818981984586173956121577904195467990713613552167530171329663065841433635609098595851250762703206421211110521036808650471113016708396953229139486867310103655027604789808221837293879120435553530559963316356493845746700312583711986481707050268582026853290139318774497808305859503681236913861829020581915128663754593907412787576611998794463436181682462585225945549356765829552726492761121388468063477899657782286545430105775277745035195299436124746925363907426317583632929131364233779817652816625567869739940886274300934668875333069141539838503962433714200268833121914574402361902201917418228086843290878565373694905253408578689307057803268595220896564415483457787392967567069688090168755981997324186685924180096328987375233940074710190768450472019647891209534220316941188944636391200826805735727210472224076726129354993342795059482092507919038649917590576793722975704184250700644319015081858223437022022001318887446161269059136838674254083098157473431102644622894226675889646343469625171169597629350698728875623295689311948455944329638759027227629929359679404770600315022809513288077924655730379765324376005755911721857602784757795246806923065081358073778690866818424143453550822681005710663909479146790755544270863900880018253579661554030080036007076274797732472691769130982636119243381909679441973146687404134480180064455358217764648211264261285355895383892958313401536288629996301879113938881836028808214116446374603758208941856169210330120223241963545242010255832118026114642877556266132472282263707712027222834529620235091962585225898844823569058489312791418483100734803618816554606332131134822207546050423566259414589286830372012846807562769081605005347041157341263990507939323401942267181086605734537355097473107539334895575601006888572519380604602323021345651620507171642249810887644256881762935892460566113338542516048241649603755523339611817568617457414193615200043208517467515252784684002263759947974660472609825227061833957165818826359491975101859557712081269025041305679595519691668236605820063559404684791972931489875413471345435938411288202810)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [38944762048520955687408959950427648,319034273459798214422588022636518839813,187428449716935442372303115347059611143,88065510122531507596914138475182206722738747610713,26611551472501694331934218119288485,3941850149484205748954369037990,12578300918520462758708527655868398727965513425,721437409517946526535355835462225065710139782403462877,6277775276463781696992089411823892631357153653902707267302,580163888291540261634106627917041939905145410199865714081359422609241543529571582500732322565847678981899,4752700335873719245132687831974633306058404291223104779222199631317319338334338189827644266362014197617334049,24502874109260193320881697697503012,766340951912416036634858279345027335400207172883748646,19982861663950575724766168316835268115852695336,28272990826266009159676128142716408131699916935613088100947634643673028412,231610794803681094160853157800014382094007985624322565865769696510707335894885,38944762012252738341072510657763175,952905618907029292435490987557516206675821,148460836718,24502874146735860711267074377717615,308309292158608258978551664,51427927392634344607487485861391073991860869637729904981579664,4752700335873719245132687831974633306941827823612296944013848381688778596248080138265453745422817298263644084,24502874215645665446969065070860213,571203542291093471289572832685558584907531687612669600086082358452758508909849579730614694853365254363065,766340949771370262368851529463164232914177246240708538,318948320472903745996960462034036507819546001444413061509380118169088236599084772218723929756584673803175885865031649,5174706322054259988305450598268307507930374942200470892210724569992039981863506464060991829315928880220510207]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6869603242745266268364097783196697418678716853028401827593641570184938080352056272481866021120481716847225463955510253650702330606765288690397769923787021732955217002616558318782431615733721454061309217870823366548432638680241176179228336385465445791036075450691661398488609992091181614936730762905576632314378293566036704441521394025414231277725510310133051828058281049929944748869667218472869958556132874408406467032094019338481708914294944090619610873043283708458243796521892378150469904897964348162394707389075510168202249854626064821794525189741214319177114733036077828046485323010177620389669290327182947637549464017584933767515796280991656503536879462605108651502917133203345463552797655739383601995255483741984792159169619647341157022903788876544955674850692496575599010991607478407332937531622937993380719443335459342020784747695807087812384696744354626944275082341573377764419181847536304312406374813224230624529875194286378951120979175432788775392881557898983665668246683794633037531516948673749754949800831027085652464554219873986795396260160690571498812541812912359002694730818542651417349113538461655527057603356131822763281321690161901994993980665715754354179261894077409544323696195809223653264664759165594573671063314762846976482287926829286091403722069097898236042148197129144478532902454917123107410432406329295565078143857927044952501825898850680285046388535547710767510014482713995067092572762620621935559296639721246844923606149347604757604235479687363198696939582136069280557116423425429039654385561941758290485389616127527291697267900371097523545031901830113471296826041537252487887325931521261155232419465251071952435368911666060310219245382845899312335988620845495313753239776513863277505317273276084148933953328118823774353705723937607095072796744872749492252392406628298646510040814631683604934922346810503461027518996129950898502543710170437761644201052397539263090100402554864522494115661952122127672924477085448170420859896797361681999870378086248321067524481467929779561079862731703792567032386627215978303042717661751669886207072426440571147086268480906282289414628641853500563551069628048871951018224196163615565652507821618155344441123553324269880688762187043456693788362042262100228109395556271130204209899414505972239074843752292017785009386891048937952382954912336816634896974596983831199641889531568177393816032154916701470337594479802955163752325019533093744771942768524129560306610851067267909316920887340309222805222964978341175678523675415695225402208732396737590833394154538898283289326606806388204316660887293287239836767602179489952832469245742323145744094429636216959009325690331261224495578866039446959141241780819108255901070739049754757114749223049417796586617219260948088083222409594413532337587106838048881121537813674795979394736280891396622956944629305280153369238743764576538207777086396990033470613901400441310126423525297508)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5811917573165334802979642405809210453676759273488624916492,1644360053834124834132871930343378427254852,220668398984582678007402633110841858201,766340949191550887207055208867238308502364425873397967,220668398984575424452448907742681635089,297767842768886324675532517439380134167,200734117808355358642840545602935658829,3723869935167475475813290907987,30831451429092023611769017012230581,1393966069733855292082216440842917719579091,70820753810908187108228919386485715290840800982710691300590773106013669096773646930398491473332476373,30506011845625926320801133582653911,24015571422417713554258430401976795,329669314667782341886543331485206190557,267575383691502298408619825379850532430831420107020304217549636183561115690633687720827358,26936099741556029352577140663917025,421300393734398762874914147136337344862692188881821975185994815988,580163615218959868790611307614090979662572778565821524617770396439970118550767649918532898349599888579063,10750184341129333759910736011481489423666518522,24285554936199767212629357796047993306378904438266724812418332020967465196103513151999]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 361588221928396221213649010000990008651670567997312993609017629654463852288884839038827518658913185616104481499487246125426152599846332050446245504588285778939384142863601424626439966598673995542545437984951338415653185153341715668150047809628936899149971509113253086460198008533240257518845860879324878908282248126396313235731415820927532762930901672595556136109893123816267620957373704970362321586642069583245784982148698093105365094480553905825362245673085791096901286061974331915920349879534812147740798109457709341665466661006993021404903918114813917573366178486003849015192355257212686471031565044118943958272343080511520034664006778158743588175828342583071521700472578323293605074202032074690242814226329010848317933272206459047356519879691828897241038918474734979561013740243143722570561410500289142211477804896316378936549017397690909710169874125055688953375026515881100397244657739216674421541435407814102847156828391124544447639436762009866625981957035068313411377992567840386759835708241400991113819427004780119533914168415326033335836104659299821572121544588772031048013411917279377893378495544299021474282638027191673366909459566978621804403921542454231612964527415368772137895149906416044159414825286405403336890117850148046024989618046555108212179524633988461494011041876212241688922134200357774266163498290142712476873619154641603295935313518220360089876876810608419704224680484861534871102061515682699240093260587665047007347528934766376334135806117868444660998999784905534542636029315530936721699034571794063712699277242140005239477466102487265957565332541269213436463152604558103906310086579176285691673991413562981749789383453788622731812060884767167582378962691713239638136036074624528856115159490830848348836219676375540020351976866960276344656138987423969076768713571349171599685752049311068777388630576977711634334167262533745298444082796394892944318550648743669537203392817805762208407727296726288890287518648925848404005663241897619812611327075714052628645457623126706417940018414805230157553839616510223168531669905095253698729304797105358094059922653967436615772095562867147497418210572751514812848852688176550829452060374124251194733303929715357695638640112657840053223879892773268211690879861885174456709892261839422091360280265336784825232141242334704562286742314610918010692247120974266291285182666776274265367082611006643464951899928005515386845516167986115151430537960274837034265647024933158640079555956893721498078303056565878250371346225442947152203484056415587871457710225337752550471280537645895567168734965741962496028632835908423446519803887252421096369644688567482689963651440275060311060072385319494662958527592254299040597134087916853026841304153069343708980175122155713948432829355499395366681525776269978919868692641764011758740974308502792897280007209715962797907096)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [29775706427637671673137684370496045,24503042583951422942627205405415982,265862475865002157194043504385235360306,180786690877146625427060612515202603595,25962752089563983933327306921515597,571203542291073091480667936752294169493602857899479173716126041186401030717593653384637908323745359403602,180786690887057403723516010550748519019,30506011845625926320801136804272940,271056646346370804903707501116878278311534613162601738239632884021813232169721421349559097,69726994908579254037163059845711179891495434885440663532149878231941228225676966417401687741292452837,206045106109543777467506061348937243623,571203542291081249072439786256065985859860102680711899319498423817085848647281476363360793293384377801710,32453915510862602248077773164026864,4199373112531194322840518401011,42350324925871564904188193846434804,42674843479529991630971349867011061,41701287818554711450621881805282294,42025806372213138177405037825858551,41701525532058245126122195164404728,42026044085716671852905351184980985,42837340469862738669863241236421626,42999599746691952033254819246709755,5268800961895575607762986802172,5189572799381311270169442851837,43486615319706200879726026239843326,267575383691502298408296284626075939757779827962784757035180279354975295443679353951525887]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2776168040337791118011592513001108019662939666468260522254781908805993431652340302092996038641654536163726037133179063447684884095678101534096772580592680421182782923091570870018063338362989160014765899013882819993074746786089174371934848438549997280378264096230710265528883063726207454636063258298544740947198490127899301244578012156474177355107552886644963220747571117490398678314915747746429814786659393900284094712798358835676813216301809998089630553837114271530747748952476517898417401084674249650837356504416249189774745369729433566078280286264879025202055160744955214252368377589269344627472502764551535801980091785560019748713470025412238659817960401853824779502561758291262946944136251113308194779622015645481265295235905864387124310455914389882136604941161595880782119721735297234375984498328727990750944534996199406073833386561573231848592632131160453578084058184263257116108592236210407576243141308459217083589634817491318711125212358286202022461456629779505337636018256104821509491302287092331409166445978953743200888303835891412613442036727881325744559913092950346132369126709481612524907919310644304084692932182826655461576539130243855808341361618675959475176054530493146178412590445605671781567216300097852112702432950301550543197214595742351832811197604420303182560114501408457971583118057550551588506579435474189828262797548259073923592302251814747501129120862314106226731215471531404150447636161926386618624436457219154341764676257493392210236591209872993819542331149179253267538815238758005680957616764195115378682907982662354584282076627039162497725284512874502209074993524874319183434274694890001555128357898762953773579129477052682693225018829355421697438223917285781401456082933319628097980365688790886466129210073967031636781481232480994417277099176586036726652387547961832900311466379810441151134891531351653949215161082764217569298401182455046390416751710696606931450333308001101001550689578818396344113528337036865860884617604225859225787917331133711602794958713404519881997054229310806336012977156472453053003238760241270706945712349754657057161105487067885020392930812628373313971489887528314902197964027410807184367760960516817169949568662529768117769793742964797008502598232008852800219697082426883608984589277435602219416420926276291717293494017366817383220280138539040951579020192071883216206584629199088974163754766269269707369772608351256926708119480182696527716091878768299504051482600075750059865654997731665683884175805931172314507967485788139507076868621964628379630805387484253165479227124692726952063021511500343109476377703367872461235944414373267709576868662552134426037399290741070038988662235024503658447901271017281914974437169071171659342614851758179349470089164077830602162386166745801626912807037259181611141578383398281725640718944034585955458193940281961379079109762039861598386785696414690013768517426956671704323802182735914960)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [272548616055600164830173647861318740831835981614993781391954275952492710660759021476158466,274537909001239311398795176853906024192237806218183172261716131860065348648809154978290691,45434994447018386152554990564088838,138791066631,138791328776,138792377353,138790804491,138791590924,138791853069,138791984142,138792115215,138792246288,138792639505,138793163794,41944676733798531495709248820714515,41944914447302065171209562179836948,139867364373,139865529367,139865791512,139866053657,42269195287456958222492404841290778,42269433000960491897992718200413211,145238498332,145237449757,145239022622,145240333343,145236663328,145236925473,145237974050,145238629411,145238760484,269067353400731658334762431370516402278081196415176800187501671285654773934716954078125093,269067353400731658335085972124290994951132788559412347369871028114240594181671287847427110,146312961064,44218049870799285927118155486927913,140937829420,140938353709,140939402286,140939795503,42593713841115384949275560861867056,142011309105,142012095538,142013144116,142014192693,42918232394773811676058716882443318,143085313079,143087148088,143086885945,143085050938,143084985405,143085575230,143086754879,143087017024,143087279169,43242988661935772078342186262142018,144159054915,144159972420,144158792773,144159317062,144159579207,144160365640,147384998985,147386047562,147386571851,147385916492,147385523277,147387096142,148457954383,148461100112,148458740817,148458937426,148459986003,148457888852,275035232237649098040627018348278252359286670224744972796787239008372687898867354584521813,149531696214,149534317655,149533727832,277024525183288244609572088094640128392740086972169910848918451744531146133871821855956057,150607010906,150605438043,150606224476,150606421085,150605634655,279013818128927391177870076333452819080090319431123754536310950823517963874967621588786272,279013818128927391178193617087227411753141911575359301718680307652103784121921955358088289,42269848960903835281478738002484322,42594367514562262008261894023060579,43243404621879115461828206064213092,127616597381139409817474135336864095333,42188739131948003989034980151106662,41945350216704183943947613135674471,42594387324021037397513925176826984,43243424431337890851080237217979497,127616759660223279954587549687678737514,43162037289307330768059620097662059,42513000181990477314493308056509548,8762595218031459531729805416701037,8762595218031459531729811590749294,95713178291731974308605838146675285103,132931562292566370073920231939003260016,127614650230198544068040666104337931377,136919246339342239578329906315002256498,43163225779453746131677400647474291,43487744333112172858460556668050548,44217594224227918884573400583511157,45515668438861625791706024665816182,34401264526974030852492955592596599,24528084718333848676723353810442839844331465540693607833023795331550335858497987583096,26936753373896771997326899487874169,2931508511770125558515583163514,2931520601028285667213412932731,37159692081219339868212979138927740,32291636424574613711617968346078334,4437086614293784211702045219967,4437010451524426632295009492096,4437086614293820249297304689793,30830500683885788332523516058836098,3723878398533908730527935634563,3723878398533872701730916670596,3723878398533908756916214701189,3723869935610413541557664488582,3763492480381300689683561192583,3466384448821147227396076674184,3466384448821147227393929190537,3624840776211147409582806473866,3624840776211147409582807522443,2674044787859293618926168251532,4753961791930654664802058640525,4753999269073784576075503770766,4516285764802221305012859182223,4516285765982939033117443497104,4516285765982939033116906626193,3941811461496542637806823087250,3941850147122770305940413684883,3307908780684068547398021356692,3307889435804919377075756276885,3307908780684086572792720858262,4674761433972263605541853207703,216680227991626147812073673799340498072,4357848779192263241168394656921,3723878398533908756920509668506,2931567749578026538715247287451,2931509719957967308410813947036,3248480404358026903089242709149,3248480404358026903088705838238,3149471794041146863020470639775,3347527697054273456135469604000,3327718239459457803827758505121,2911758290802637288883923000482,5051104882929962842485103205539,4516285765982812925730270485668,4516285765982939033117445463205,4575714142308998702820923481254,4516266421989107470946063883431,215350837716757361801984392577199217832,3565402728330794740662689602729,3288099321908733349558586055850,3288099321908679299764377230507,4753999269073820613670763240620,4575714142308998702820921646253,4575714142308998702819847904430,4753999269073820613668615756975,4199373110022220940639400631472,4199373111202938668743985863857,280485769175771770241790212776003837106,3882421773158037992859834129587,4714380351523042100809141460148,4833217761362263787724288040117,4437086614293820240499064183990,4437086614293820249297305214135,4437086614293820249295157206200,3169281252668908119269104426169,3307908780684086572791647116474,3307908780684086572792722693307,3149471793893482829642153794748,2931567749577900431328611146941,2931567749578026538715785075902,2931567749578026538715784158399,2931567748397308810611199843520,3248480404358026903089244675265,3248461060364195340917863095490,3248480403177309174984658394307,3248480404357900795702069697732,4476666848432160529054062222533,34400878289681773813847194585013446,24014927634359034497631122274655431,36348613544294680262278551577205960,36348603640773628055414814773615818,4437085405367964597072870513867,4199373111055364716153771662540,2931530272877618485211369184461,24015403004544226530929624579448014,38944613459447729001544553591250127,26936277996459205673996728802876624,38944613459448024221507326982003921,26936278003712760627722096963099858,329669314667782341886975677055876209875,30507200268063640538086415674383572,36348613619248818930118715507743957,116321486682986974174254270942079622358,69726994908578258237386222748082784362012067614682516322590875285722757299507727610939324937970064599,265862475865004575045682733644121644250,4549711394572603867728902718383357571207634140,34888101768912445249870628528561373,26611551472501989533895802172480734,26611551472501989515868194491079903,2816363965088748691798481551622166021014898579942096134384049611777855218741484774,26936753373896771997313703469292779,354244615838900883189965544579389299949,5620457541502900817219817707998975871757130991,619321109678213459414463727151246053021072015536313846519350143576661509378866867883332443390,12163153856342387330883731875086823016473211623996599573759,2896563935180329289225474785376220488998144,11585384211804479402048186509637037580712217976430356538824088158603788781068617681988787536447954185906216832252360127779219670940359977,55541879522581700097206277769239507006087057677611,265862476172014914599450145013847563564,30506011845625926320801142173080877,353584789282056866021444330250694630705,69726994908580746189397734117181199883808768343277143618944289828028955850411125351712316555309129011,24015403025096113056336511836396852,18323802805699752119987750891439734114323891413437379081514705273157459687636421290662157310008631,36347989610424589072672802137447736,26936753373896771997313699174063418,252563705030931376126233574522846289212,2204199759058793745079147116475653273795448207553116833212421644156513731589832238905240362302,2232718262727476550288782617669358555330065239884873578991081334587307453430855392297330187585,37484418632984506334753979539856706,33270094733349629495796753695700226338307828032601428302614206345839807427071246900548,2814898823222011153470953464510555282021701,265863855375867962913309200399693520198,372203474579307724337596985681841823048,3479275619725248328983523385117586881175985482,329669314667782341886561352488838503773,38944762012251852933385782236814688,571203542291081249074564676700479582342269979718181928103495703720235151848562181205460577799385919888814,571203542291081249074564876800970470668002818998686388874857602256385136365672432428300007611278299340219,93546855044296986888230158123121833838913463786944,36348613544293942248382821322202562,19983776343617473274592404213491803012799569350,26611719851690145441419647567273415,4679299418448537592418833831530328738548064411580173576192570098851144468283539765729120774890978120040553951,1388512248322003477758696382742071920565732,93547479481496099601272086240072953081015044939247,6590835988628940199112102535640243848388356487238757305647703110906461713621654370684481481323990473242714588841040842166611963124102314256140309259506885434879]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1782198167210401675481601332000499812259778709653341694147074402467541704109472144784078013833673365298253507649127547871607975929807019596642840809020329966351943178887298956654678009217248240297094783664167287985253261554907647880319731278065590663307673540283126688704474412474587960671975598898891118636003959903754956416006147553110063886139590613654813241301059277438476915229901374752583274522775281344119622095280854200177976418171943814964701099226760812438589010886948947391474826606612998573160163483749930018599511824526090150531901228432167020499009388748595359167809706940466549790845747630084329689475722610189934658966177673002282646341531927217120904213760302964468285057518128514424781475190116109595276322806528174860834962174477653762303602678576566341470753442489383978686865112348499530999657920648276081828782549576623292105365907424866743683765806081302038587294316230704724136660270808127211466467110558663977905721466135405471046356396627013073371913581197560265421657202519161217565039917989257936848846619314901834625486909362996313875380161660790667128201878987961468356560550338454896246777088977176041090513541048804083274031326234444965636937343428243519411059973783618247637510827640758975619329663772077853106530704852762475181727655351726251089940445447267007652463630724581244765247840443119507494753250093599080820782060541156954981991132346343189425938441231456247933928201184310333389707305665887847238895483733654684445811569999366717067317219915251505105572728689312696347947124758376187047750740057517277008040959167003622317614996959805328248883440946044328262415510668663087791030942585987905152720016838919144428618481280867336847406954536513441002681557850220500866459256611262283303353950584158993383109226725107544490082340865909956101090967035403015333640025367689706757007384298813228232528480384237051683782674417939402684469671088280305844401356497747991562108550986839666102005411786125800147091069083617626173634229571572863748152759081066577374766283561178538740736888361258255791399573769264266517227677942148850073906182714335701681198610982817724533743060413764060416763310957292695019324678452428562808264412948524495389453659834843554627056856738214962344982395656480499167825774617568362534583242567983031878262108068167479409772918003289314387043052751125726983236996887201729631109126452525372327390416824938733198611399482281498678447707808539506365819247993897027534376295953975257906070459295914543401446890468440432467991040810581262403157670968827627577831149268212669446847754121816649506493666255836271101043720665657802874304533761033333494299317042096559110774247125346759986076333581013823038700309547644228732975376929319749297380452735563723304734885515688570672256242157058086500186759492570641326390699771847283495708918786598627155217027063795319203669309505679847540151297904711579424704548267522570276684019261187213882536423473904118327358314189475557715083837734104691730116569669222258557492341237439034030415660721639549597580839240998161188159228383618682527745244203908167247713508159237149964933194281778363098949689845334407871276025559170862785583858212715531046002097245201500533988168256255445578390848310113507716614660313416220670250384535727043895128645764024394514591769667848839589399681845157327146984480926347385562617773660750551888931261075738566996806548585267341934780914823513636389926199460675809518172738288562843339635800617209010676978468296060972457510140791165262001225330612055682912522649452723115873801856907510138839740768479025299223580116089409722896351640200054210450104591989760530272898111240311395058746607285364622007927290904432118448497356936207655021782901460868502423696505524646790802524565726075678477808156543497486574027669690252442299499293131083143638162106075482104423872428881992258702757333360911482217816706974609069038)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1341079759840499971006083916684386130050996685400186427,2874788520043643710325391624171279861751462,1017796326450756385323303527610906519970856638473641767,157122042436485520159703673733862617460938336804649,58464347726363382975652953351218050100584639700790,8511596058176178471357807658276306838907899174712241416824383054401492900205013212078184534744899,25962752094399687247816819930996548,25962752094399687247816819124772677,8511596058176178471333382322741044259339657274237596125531954960140110124823200597549965035806642,25962752094407951443202838046875571,2700651025758472939899007879572004011417524,2700651025758472939898860197533023278112693,4679299418448704474562613552987426567609283151467010122598333209447922346078171063672964290192374379973812204,571203542291101620430006552063058578298664697105300608537198052156820009088019094760359009026707562799089,69726661095410289068209627572826697929586822890788751226135894395087545919616197881801919196530745343]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 379662746164820065732412125308102179173412382564360480058404614715717735244269167400915744931980158050886915999856754048455219348628531811285267054151222519444912284058296928208183189839509438972273517983223170794033101715530289363971807083793484448021382950845690049619652020084068409052716299005153680295276921266136475858703163079502496610168196749978335757683521154481537679438572399447524422799508526360716729288501380399628342361309231327014279373069454822207649750372425808573764434339986003714696440832911499168513753090596791425489822546894268566141449715742908570426308038709705344802379468323433115820905077388511860567613633273376893828050872968833916847666511172089186910508381045678239655773545580561153160683981744421613425774088403376749423511621410405671679707771176491782693248778467091480358392828287134278050970985529686071998518115322813984097036133942135975355763350439291883934561855079485815235391681441548722859233771399121874406794887000584045376173418450223743913450391481784228829082475387588063618452053615582667548549918631367916463576675930356346002017764652652050739819381241111794551235485350509472669340105132209524704712506263821420876050086263809636417343241447347260016741722385344188844864324855677269701390895574225996712149122812725024518313993559835364564185619992373612081529695734657565196167596532271790096193773318259432761191489931113395082938229401634191320942261746616507624939183381590186823530306998631057909077215243136414453532169517627673278222382791315118036745559323755299005055501483337595733805829174471104509210309956391602838794590483715284810093064072835463339079081327801810296316552575365452298109249937089838403695084360024525238603789926284750855561533714005538306560442211135005473783361512213980660701365377338821451908436981621868168780785922602859719573823358345255334892798795798254595143440947072347030759399255567282853323190854998145580506886261151655665099402612494690092661633098570881477896972109347288862792663045098393271555733490099521962418094726154782180122437740321672297296675091010244160981673756940928091306033307362338190555130376871255316476211420407709990405828211050310120734493994807433254549060612510724899005485914461846271568565355072567663885815967476423790745491575140015526646031650776251101552583784836769939262064967158230953646689985480412993396170046836268447695070852618759193567431428735573610493724398556592614834490867142494023456037144122212513806061996574592508728026750847592354501586066079183128516866833078343047124025991795971115569835409608042141837415823631296159682840988108471921557714743693870491705330118230804781159947055333472870169088310199086777378495142807224270714694568854802085698409110831477800477677496408319150775824599062751231169048100524741892023669629659488580780690864)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2236792334680145522459442247490201918252428151054367563661462964850664592251475795798295355409,38944762048520955687397962955104281,36348613544293942338457013966610459,36348613619248818930129712503496763,2285681198112173188529884944012026994117663392502350033676730335635169743445795876746696892478,285799435537612702230394078295844397119,2880193821469335973430541766318724724400401,904041075565377921909525143115272847847696676619231618,8511596058176178471333381328822165514098637394562146919052341365391955276561991764046431731687880,11630833820200877787778688761934106747377856031345951630852827780263701465488052811695203872745469451641153952985835828935546961043497471]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14598413861813626796981386561628781348825948539403574355670510798036882383728273013932441619807978606984299585225660035758001990567046483736428172333094125313212821467244966798264165615094549680748083155115656651467175364126994664886660865463219876618699729306330288095032994027873422306191620067891992794855118476553311553384348567768518124599498369796213663703167404967628828830723167810560244081975686965456644020236400427842055816191176267297893661481274480764295935747318317979359027072894698715885098966856706877114468415511901210774991341510046479708354090038079739871049322480256823674186444949724025505554104851131619540560677903244915169525938391600206336227656822229248363662900949439559553357466116970286603977889246422851381828713728310810409201741462711758225072624100885402905881080667238013038756325536306822574751984077809142801118648672372745589413447841848884621021054354196186697293548095439676021892210272813323736283705661943836695622809818827563684956245476629966416735032857783820681622956624743419198412065784570639761952953097740658147207555794522757733164355124595928568492357872002935679506760491706965018548728980469375516262175299189885999909099462786215494013210549556820151853692222394658723570854827012903943269531926967557399786242600664984784067419466467734321106942713385726431327076974044702111605764547732132475226491491599109662056070128303891293298298054140993385931495971875796343948875022856536069441590690713198536519298361815844885935180041710773094538315611679590940813367016333712061633169154491560746136477106618533664504988290771091841955828782868456907561036064822836992763138243159089823366071177024145631535598958720608358391099985380752975959026767931313953649038664119920908056027281774418255722762848570733569941667215544287813044260155206583174907043576751535741799338630303424196688870703178137455055147106447358678964565296434004311654281178855847511269052312210627063218410449988545934012376773645354192991685281118901012021903897757064521166680462994940700573622045669869557916724858082661230808775457460213584188893352868654268485001950327274625279346875606614206967768333840918701534717849316081837007160890234154151500188492070523677903043124469123115270187450757072961922314743220200146828212104945504590890797082365245248855594541071017703953994892635620554373392619503022243807479744162951493259035597761891086322479411257119510517357075305586646470969936735285301993760175933187092794236854019491841173830299138256391109197521771089647362344549376196543814005554515184138844411630838723765961494894377385690291435609606838541673428532369348113507821575257360660373114788161881623151116125333382789656103778255760721221605756176870673210076055869458679155975489877189849755503668923715230089550482916218987028455882030933738832)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1039013190695334286051438150490987001232734842381487243356553885618571923554680413631597879819,41378641290188386404907991969538573,30830530399283615249887734573474318,41378651200962255605644569186607638,26611383109028836191610010159292953,2285681198112173188529111665335164427662468031673496716389704336220339280013072302992329318939,2945653665003042088581688901435088437092892,26286993318060046824709804441838110,204715715834672574343773432228915323423,34888101768912445249923409650328096,265862475865002155865607695309296116257,24015403003335005581424214561464867,2918337352985941592883281858904180409836068,204715715923870747649659740058528391722,174443973988401363246565036099699655027577094983116954663274226220,4516285765982921018718397145646,34238985495089327422093531833016879,2253088622490821411148816534320614377085644537374841736379526089030669179216858915693394960945,27748455804794756830026510030840377,751327671079381300143742187551609514912241527158022714,34401264547527393225536329593561659,36348613619248819020188510105641535,168821191800840131848027118312841203506587338121799,38944762048520955777469957113127499,24015571422418008684149211246240332,18323802805699752119993178645622733310984371303359661550208223806865628019848367585115051589149261,30506011840789484884347094132564559,1677031148742631301095789977472634523886161,2931567749430542671314674819666,2931530272730134617810258928213,2931567750906282192812317614679,265862475864986437616253205729169941081,3248480404210543035688134419034,180786690857339584945564070951157768795,22068687851214777970012093631701596,348928272010818129802198241841128776286,329669314667782341886561350289278378591,1595459959802725429652189596414422045134519129371419237,3248480404358008888690196357735,269076216857204261092638056723393087728635500026385448468948642857109268810357889494458990,138253991962742876746046859520825107056,4679299418448470814298495898418125830108620878100658185975795483529661557293810210229546603650913472993075826,354245183993966258135752028319805186676,2814898825899734948486219871193763530482293,34888101785837554388561591849427574,269408099157023010857464874322448136472502234062627451,3307889435804919377075757359741,312388539099351519781270118753117086334,24015403000916416018380015402787458,37484418636611283793597867063976579,204715715923878005484186006542571315846,200727545634048443732645679314963473032,12163171762660448110574715788735816516173828898295849067146,206045106109543777319787973784808137358,26611551471292030570492455897834130,30506011845625926320801133582131863,2700651025758472939898859693068292361462425,180786690887019920529457664759905526426,24014917728420868575359661779755675,3723877189608053087101741965985,24016086405474498940258565040120483,8511596058176178471333381328822165514098563828789143497576889431311938994090058972451986712142500,24015403015424706445376282910925477,30830530399283615249872344632402598,353584464743682867896637870471059153578,24014927625896258540359344638304945,4437085412451604391172205093554,329669314667782341886993695853505946292,206045106139284562441307294615890338486,24015095995414188626730668753363639,252563705030939839788697532302248223416,30505942512518736502702754286445245,329669314667782341887047811617607131838,26611551472501694331934220267070143,3288119872614595078127415239364,24989711416483701102559725712351942,24015403004542750683297541253538504,5138008103360051267257311245262930813369976706339531247087854372475263559116277064570410084866975251604546250,42090562382725539981371893721193929223126849178333439976143703019682377559353885789954390597432596245713871020748,354245183993957794326849152608494527186,24502874167286566609022247913333460,24014897915335315691232747059421910,41378651200962255605622568215618263,24014917721167018437698118224192216,27098200556015585089220392424809178,348267877318712142683245419468543042274,2232718262727476550288782617669360162268109498875149120953173675749909975633849175090165490404,3307908780684068547398826664683,351586159847331051444157930458828612332,30830520495764333570149508827226861,30506011840789780536655427723371247,30505942510100884899502292956062449,69726994908580746189397734117181199883808768343277143618944289828028955850411125351712316555309130482,206045106079863439670147300489048040179,354245183993957793293813470082250154742,24015403004542750683273349849850624,26611551472500956462171267321209601,196739779833645886687998519554443846406,2931567749135250637747737109255,206045106109574001498440136028421137160,1341079759840592533127041922650639879567124523192427274,3723874771756449886640411517708,204715715834672573900997489475398574862,329669314529127012267511177946068427535,30506011845625926320768148233298704,30506001937269170889537466087023377,36997412994932974555168432090948370,2700651025758472910881983727260947663201043,12163225639457431114179005162554064753025782209764799193876,38944762012252443247195133672203032,36348603698803543262561294213358362,2931588303825807262225699218203,24015403025095965428340726094668573,40242836246231619959596413208765215,2700651024622568841394661654154507363722016,22124778550444591446594293426587290517248582435,36348613544294975410161736666751781,29695695911199014045085832713806631,8511596058176056913743435394053074262940926222495424355785018955776703771912564405632241813725992,1708154090619484610858407167776993319944183926084848227876623120060549075511216108517504472195777741810826784271639243038974573388585,41378651200961074599653096927503147,2700651024622628290324645054591385770304303,38944762031595994230822947792102192,24014927624687332720740317417153330,24015571418791378817263514471899955,281815158925738261787795402014312211256,8511596058176056913747960731111235974090560856285617232818637976310033356014307109403432483595066,9926833213547354015337638831880123439403967095296716651857730440493557552893187947076873974542362555934876476,36997413005813749779671864846852926,227315350190566762419493051415436927809,40242836246230291289558373325349698,27748455833809861944499745350951748,329669314529127012267511116365095772998,2896650335486922270927977336381814061736775,2700651025758472944737219338763801766404939,2700651024622628283070057119235482987176780,5051103672675887553964964520783,329669233399483760924209034749625672529,1595459957349382108992000183049648198050710214917858130,4753998062509238274873430647635,265865153450081387399248813215248294742,265862475835275876673440246468148994904,372204529363633854591404245344308798297,26611551471292030678585444024492890,30505982130226771129770626296587099,3723874771756197643273661883232,354244615838900884223001227105633674081,38944752128075679929761952311550819,4753998060147964961446329066341,5620277838513471104152997434859958932336878443,35537218121317955232211248051069806,4753999269073820598275452969840,351586728002387962581041538487933838194,297767842768886324823232579614715323253,42269383506330724808859309045883766,30505942510100884917547477791122295,43833175063368401724280,42269383506330724898931301593293689,43834058120782575772538,297767842768956450637517797513793381244,206045106139284562441289262626000118653,2253109510309658355130549969319171575703968673999124687675254869246208700541783647138175525766,200727545010051708318298544116743775113,33573948000515376852907983584752796164309042760493258883729674556201387258181170799500,2249014550538152438978930183176633580618476987034201068996170458182142503828962085946797368216,186104251986504738041974677508349731737,343610791803286033674377261040223232923,359054658098656165780104095,271056646346370804903707512639026108924618447178745347737997975095755336287039862554534817,8511596058176178471333381328822165514098563828789143497576889430987341197759941894426854768616354,359086538053597608091558822,2253088622490821411148816534309095443327276405039050925582242150758244337265271333247163343783,303082807254484881893733984622384096168,27422946905149826026989546490667946,484814970777868088527397803,1426203646406363384273394836396,21905774902143333542426947486852013,32291636405231357677767748917240750,26449272401930184010183966302774191,23853123972658047252904718855414704,23853123972658047252902510973789105,203386325559850936588295129537867522994,36835133924360283479665662222246835,36672854840491327065958419338994612,4199325962653197797241613722550,4437086614293694133112160035770,4437010451524300507314308260795,3169277634155644652601455584188,4437086614293658086721343988669,24016086405474351366305971874014142,2931508511770089520916028695487,42090562382725539981371893721193929223126849178333439976143703019682377559353885789954390597432596245711455101888,5138008103360051267257311245262930813369976706339531247087854372475263559116277064570410084866975249188627393,3723874771756449871246443422658,3723874771756197649870732567491,36348613619248818930112118437979076,32453915507237153225034192329909189,5268813058533514346204580946886,5308427139790646515001352922055,5199430377267353556949168989128,5199432795414176724581936767945,5397655544949697129464526447562,5556111869978225804651614348235,5278660957928441062175480718284,5149915193842761513585971798989,36348613544293942230364024766211022,5120204632899912386988392817615,5159816296010221388152397013968,5278658539781617894542712939473,34401264537855839076652308011033555,2931508511032147689380639908820,25962752094399687139728229582414805,3723874771756197669658719724502,24015571384942783979584009139954648,36348603679460730148709631205024729,40242826342711010330503845198177242,197398795728060430382278419822793565147,265862475855098636879760462186579239900,265863855375866753692341680591165989853,15577564092362419610404890259661790,15577583899403343360427663064015839,69726994908580746128674481802983055981536789101354414286311808320842556054287823000231156912294503392,180786690887050145741343654714395567073,181246185885242092562592982848356312119363031704546,204715715923878000761675388690687992803,1484759985806680734566151157740958848232116860325635044,1484759992229295328476936901707767183290977016246445029,163706025371154781616953599482190788302644208739302,110356576607101797108096330946540970069349691237351,1229689590450523093336689364671039220353763818457380635440229844880088476577896097959733740979677721306089,32886730854124797821054468377034102546341315060714,153389468671466887253550283499550055734216813300720317689241311597305277332371980339712050416188924907,48552154674371923911661,384494083804741254142672896255161669472520431892962243954214049934838642811886,43829788191502278697967,55635704398676391732208,330041766593454182076883953,27422946905149825990960749471704050,37159692092101738298115086899848179,26773830569670458164952863059583988,8762595218031459423623622881813493,8762981469831269181649889574102006,43162017529416284924488251405870071,1039013190695334286054309573561934020109636740477289903244311266892199777809706909530980393976,4199335635830786269336103494649,993845969037969559076463646693601009167681156938834938,1676260545301552901382665167231589933876855180138914811,13046170502201543743410023302569245081415803335084165145596,707647313808942886758588106803519180170626963419207819733783553021,26611393012549002900699603032843263]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 112652317952307364105472768838949617289393010467578343524101810122492709564243420644344807973407214572049649324024333965857402546726325176597905486950644051745341044111543949834597081554933419614710205993686124321091594406470368177819437076801371994215497102263401108949693543322434491505775472944252373194267736315146486593206935326036736658983630414651188454640599773097688299831928094201947570524339445171217254737698262818549083611420132319196599916087739936934072227334912729114666288461533481538480293718171065307290134503542693685624476214462347228380066432881071888717562655014991319472521492243778782781191945990576666021394823836632767863885556767256459661847354412505354924698034891244395654156111124991484597916542739480307600159534301145549224965654327321358674749053493905907500736907722875401229053493682971996485920372650599802910685440607327205431269108996188512505136043112768572270040132882176478337806653189724840193493569469685020651048717010363883811323975167436737287725081585922265701718671480964782245178028095915969719412042487688075151379709662145471241133243897644602964298325455046544835148728553098876996443820059217706560703393892541050726984885237309044505124048075329323643051592869798291055098468739074543013561012412742356453313370147264253912764421357339124927322877034082573980159828561236153090380842863154887974048501264638521452009375928463312463193685819769029677219885517300455607706491784827703151547026054360929927628730024833835080941953658487828748053727146095007029423568462756333783347723814455570629112807611800273372785391013637570297902253795627243093097066137545282954643401207971810298364471051495900190703359964506131476261677193734960156656964206600833601232977217089068244625279141338031114899692037128017759854785064228271634541792509179672096305732623962461578111407971778902368588592794171744783354069687845250528812141315439790985324262273992063993121137891149950644469937742274833989714937826944237209740675858813314475308548523092484352832880150208858813640347954738671596354264754608506837204160890271663816187421047339682360289011986602095015345870466219406469788526081019543664241997457811414131285535463039607083652878599815232427172658731338299285976333502423353966123474148051010884949325604308802834978177198919375988657991967954188196343497890690629632266156349981188410029138033731731737167129815147190117045927315534180476313211806351189378272586156945906854920285957634224937063402572038415688050211364365794136960501250012478881002382054641581200321398438085620226878100813372125238984781327144762305839036068003357147426498522203998665067554587198290040753382656231470444629288058523973768308095666052784576827658552777006454373424363078932446029022828364790301863730645730044239905089344576823849925209010899249145687252875813487825145715841130063274911267601796358377518621690710237471931978335739835009155535561499298757810004523513459928739689956149152737465865897728174251482362090486409733860902135477631279655514225862578668470300377732709573550680846990928654467631029213618944773389165540380485152326097806492784097478619673200931562946781737079190817382519960748205391976070423123419210739654840013874834043072442935737893298018942354157532514509842252632053461476371682118472958479651391553924880245834597436248111364649569208852494775376480034239393254955886387080678721896592028068062221942382621782793810888519883573894199390184853943380962685349881113019237456129508944255510036014068548475286327853594762404734301906587265579104082061459746269372437099423064762172388804551038323166333855076916510972097939632996419279873969421470138246022643266555570019245002543632400894340492606154800093001580320485601442358333316665463606080614469783813102246757670626518999179100082730635053206576383759434340722679019671140745645499978063658955893836715154689516984464595755849936228954203692093694151983205324245904199516959470847826935508221675069463697734235407049215402757424284914983024693887304184395697439171503214388753733253146120337254272592493096887438375472330841113031717166148547190933396322689413851860429932334056)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [42269383506331905562609613042525187,6686856682335079507896354508159535910949128147187002248253572974683153,22123733193708003007256512915451443979694285843,26611551472500956498200064340239383,43242770778445114142980012639429664,36348465030176330114072247071155233,329669314529127011234061102679575766051,180786690887057399443330880924664701988,3723878398533908756912188171302,2896563935017990779398043879188531699065899,37159692092101738279995128829879340,4714380351523042100796253971501,264535763353474756201991309898597639215,34059303970816331930940065546129795940752185412265556716615444915705078784545961059377,2177945402042579981707936028535229224821811,303081509101033622453000683732127032372,346270140607149570930146650425288467513,1341043953050303692792321076951886001138590408499471418,166631347792662100779071171368931768274433159373885,1365044001117487929582151035816812345350146132627530815,102286271552,36997413005813306931700094663304257,24989711416489013764852949767595078,2052702877929124645903210152585007542150217,4437010450491282843585693623372,4516285767311230720409042429005,2824649826625844211936448949158057313860445376257290570011191010404253998827421095894494707980735946178755348963086410830,329669233399488596627505512079257248847,3288119873500074831258585703505,18423927198008544780119922281347767354519540759004803233662550854060240225586439164866718380106835,4516285765540217175348414260312,24015403004543193477223899436590171,36348603698803543262541502466761820,343610791872621557239770770623390917725,2700650360008570969491268022784478535918688,2700641055169211539279876315016958179714145,1287202231928277182200142455520274339261030427176412265,4516285765835365080527230215275,4437085405367838472092169282670,36348465030176330060011458282923120,4753998060147892886247217996913,38944762048520955777467745472914546,353584464634741726735062828236680897653,329669233399488593970904145081876882551,359576863403677153798818078271645525112,38944752108731538506212998047081593,2700650360008570948939381839642366060176506,2700651024622628262516547352407702521685115,1595404420867097256681728889255074673556724579534218368,343611846874858987872655140025574597769,329669314667782341887047864394165265546,329669314667782341738987399898625221771,19180029382980763326010922409612572752151487628,2824649826625844211936448949158057313860445376257290570011191010404253998827421095898483365642603585288654242159748293774,9927157977628895532514114170619759731070949846632756242141096731027285009904352240892922030718433826146100369,265863855375867962913309200400767263890,1617090934604280949211939098245918508557463,348928596598719402675954264545849156761,6670228798411354295501745248249089763760267745608138335386,36348603698803543136440712900682909,26611551472500808888218682208199839,32845135913175251261533121403582581577479801536558772782340372381209422114682607543457,196739779833645886687998519554444141732,30173966186364873789092914209696152097987392324747197650110572562046096927516615812262,329669314529127012709926804134576006311,68704889768535201986064597818635665707381624148831894268650664,1666142772828292549905123092986169907061930,30506001937269170889530869017257131,24989711411647997950219589423768750,25151990495518135063633940775216303,10000865737349224891283826283558478124471507363377173118714600235925287003999371021975389306143093060927530162,168821191800840131848027118312841203530778204546228,2357306247030429951114795394231,2357312293725581489278889862330,38133128897534620236136525740057787,40288013329350044787900,24097285393923027603906046655767742,170161873499202369722333742637078226115,153389468671466887678649934900708888264719986430257449295233822127029447794642317472165911719511631051,3733735970368301969457898136781,520872246809368453492325991097424136347432607222801621,1568127492800426410089356973602446252352726,208514903640073805036426656222777504875999014414654324691970595710516244569240247621765682641086150123391941439409071889183778007,142244109452965616149556444025493103836,1211824400103767083453676782950667610795595426052112487457374906210014231791129570362875602281330059027678,91545707743,1829385139413248311540783354949139997381198643326378777146622801014427546154177268061331039457,36348603698803543172465110799099106,22799211179289320696773422573462755,45600675622578395653351,42269215117471162128203851665417448,43893669991815062738214028346074346,297767842768886324675622598228019946731,3723878398533656491556548158700,36348603679460730148707435671463149,4753999269073784573876480517358,3248480404210434936088977515760,30506001937269170889504483959416049,1481004571746467188978202813579266223252722,1484768762577240275642494071526380411887058966063523059,350923493178663382704348382329758360821,225985960004859883121437423467369735415,3179183572912907672899575457022,47371563053654512608511,191421813670335937805569976023244350721,213350911039757357404988684168257971462,2941454345225658593522458633480,41378651200961074779814674208367882,285800165773683075890510620397005120784,247185130998701046079925612452056285313661125780093500620121256302355756066165485554672913,38944752128075679929750955316225300,30505942510100884899528681235129621,319700023431101727580726954712731428120,133426554137,30505942510100884899528680966235418,904041075565377921905630841241999991822377204750492956,348932491296809660466281005539713426718,34401264525765105032823350836503840,122688939299,388068877769407265973052709,2700651025758472939902402098495965078398246,388071239078751689385289000,2814896167119304057994264879638778559407401,205712778838913311648423129355998101982504283548446366685403915564,60127369418428579104744267022968360071488444304284721864856617060782628247793256576744607881560950395301425325360,291121621501903273450427572234391070002,406205100536738040784592455944290652195008554017769849711612346936322354619702,36348613619248819002176310619415865,6917763029368346760267308260017350279428111137934117399108223311839515710960941275632744482080432784370935098,8511596058176056913743435394053074262940926222495424712645942793103289175222782711476200531862843,38944752108731390950274806880150844,344805887039287623527398553364020668195855148468907540284569215134247805552895643560322755566713095136230614491047230,312388539099347892855931011526531163456,1840350064727867873146225339964625327859009,81324305640115875754421351892491890241570575015611419717375261170615017951028086875487284047033270961195954775363,25111423198109535113332885581654124277511383157483258131883334,338973910638288843288642360448372385096,4496472679249391230081975821642,8438462922218652144573797151909195,138253748573827632040485981406441776460,3763488853013203693685460870477,40242836246231619833434049112188238,3169281252668854067275066942799,3248457433439234608620227503441,3723874771756449818464516482387,24502874143112625009266541457876308,329669233399488596626911032522881639765,36348613544294975482219330707957078,36348465030176330096057848561673559,30830530399284352705286530546443608,2069001871613459173593639282677774916887897,8511596058176178471363238283774535548204384629804909934945141986824157458247170194170994104509786,658839173112475542384220615154782689142107,18724300374934922760443149841253668912868263342373085655414072435294652413286908639778047185659229,4549891071638355204385110300131858758770992478,110356576607101797107680383093341082296983585301855,1211817838318201635720050029778690461968636189575537099189929560713950176699351354864063873978178257069408,1592550110132024382740481360176909799977499658362660193,435153122846067089640485202196462629158326050184179990721476742938300637029731,2060145019929749903983484872036,181448059778641439907432735099429430630,13144250228509732085025277803941118475626628276869793129831,11419293828651806479085235473206099491153257833,204715715834671364975213941032007902570,220660610093621954070521570096199378283,350926333013140101358080030046031258988,27016823265510902063684071874209133,2444758020084025244966810281832833686611312,38944762031595994212804151236109681,170161873746808514122800793972367631732,170161873746808509400434311102721369464,188907204782359148681864558178832001623620879852925,26611719850481367213785215750382974,38944762048520955651366955906540928,2535573241235889011043306939780,45191744189520708703379904632202629,367552231279353863301967535967615493510,36429743257668148554839500790965639,21294430418506025786934206514259845263562551551954648928953736,31584536980831462466955,169496124042945989665566130117869512076,140912934385429305659331146477365241230,70000534789114558304767075824164891908884375831695793037008308156021544452617205878461347153860142479,13143681514011552953858130199951982725437948920181880726930,20690355645787014686121191260038548,2700650360008570969486398046258649544172949,194748884720298308927348689736665649560902680290711,1023782637246374174374468139226923248000974142375568794,18290432084325340717183281148853140786764748617292216377323003427237603520941039692606495907685792,341258444614200913996833975057638725687079334980986273,2874788522477691342063081152862347763983778,140913745681813451726148126357649237412,680645160573946205408298928809460843685285,8762912169371864912962428359255463,3258315008963877428407801324968,63734730825569187176483508089607018530628751374365902544376094658560405778185022693456033987382276851957480072617,3763488853012987520906568312237,30830500683885788242392149883528622,1113222863857277274387702469848382613380544532193968839487546728682084284702371745453785859286454693307828,227292201542309580394006947768945104570624610669878202241462383483751253232569519575180735,1229767784797474020953903515868309611406077643656341108701012200416779257231405933299988037804565076157888,36348603679460730058631044003800513,44542469366282470133262180394640834,8032388858218151860399957738628555,1959755441898655421061963973395126509269624826390608150401687600139116910055912527999886468558,206045836910186140239905811011669370319,30505942510100884899464909291300304,227315350190570389196951915093632984531,37484279964356260222626800415057365,121319088017330268441941222807873188454673724581334,1069699889406013868998261843417,343615579006593158382684746884321715674,21455756194488672752348221583025641741260072413,297766625527204496884811687162557277663,1676260545301552901382421718863791123481600361447826913,1486409877147907927196495103754901710284259,319700023431096891877430481797523088869,2618982591947545738260058080837899010876903,36348613544294532526174381055452649,36429733317878731373643538887615979,252570520663333108910138647590993307116,32291636445128713828308099138692589,69726994908580746128674481802983055981536789101354414286534837550899345225764841838932516160519841262,119640662023889903903174775599823693300,30173966186364873789053419488727347191646548760521333551090011060405061061419425900021,169496529740660502482443517802074088950,30506011845625926320794541882090999,344805887039287623527398553364020668195855148468907540284569215137238037724468709342722509602164864013259760157697529,3169277634155644667994081371644,24015393153007870083274670648600062,26043079450951229244689032878859775]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 877472706573756307171653940472698197479889265062442238132628292339941891750661095153751291242622562601486826432980020954111149498156260485751572110631818054105819327400246604472679996831543071626078643355632621350821672306086552996965250634870306287176414139298976718894280431789047820959734426543870211691342909915206271759502784049658963411596202177209771054850894902805601085679555303358978360769076770254051945313652097446905385591334832263210624515702167052364644702900294766580730043831766770874704701663213587290619931090607557922372726361997956055862557416979286122826694538282762667022787847638055350821519422574322090064983034381387066710892221320182338113772131400500199044104199443540153171544141794893943876729075784696917993051834369496943789164714596358153091078184501515308016453830055666661235831775752832735500209647488981496463594504002359251762611989157995780770437674074271017544141659179414493146404111503550458099954824760206266376761009370665413472929410813405219716823055784603173553625953802370295016724165451906800946759710644208108246138342688865084402565412458200019224617997117142231992030150014363114494276935929069576090367750160479311207799189842298925196153874518799800129330531424021910787438155211931009847820060846017506252484680864384954883653559391629026589182566950387101596523174024799438824162249687169842835891362356400886170572377849321894762093569192999698254172018606473448715187523363581531766516036035484195235040374389273273482740883288244168739384134979461257956266853271807050748228334257339282479049605308643210962523574619700323638953831981793647060044801365954300489157014672211009246583483537935862782720213501432882893510471348182030403092848734674589006630932162013084286943543494650783735693742428281310005629346296992008117051693282243079835203532388436060382531755733245075363880071576457240781037255194434022747167117751514410475066585794109665730813189813201266514406077681218827066218034143146173574168737184752667359208334775646683401868306500326123532910496760421869959995288523367063716432710091229182152159543096166637034999499956719490576039759923581160659325994845718537686820613548014642385823725538928754506903245377211963362719204838772177006055094463246902349913862141591643924123383507312251614511041526131640129046073620526817990123551694710411266700183139708715442411737996127344703251262040390533920905792130963992123135814860371717944966389130950461453197342576495964326712915401054636595145144755334129871690446843773113968782611589153776141244190671210284997602456711086353593601279463372691128170625592072876509633611637691138463268680507506167482644485194222179317135239118595071221192601012791495325486473992449907536602043666834297627745477481918097994199023950026306596996429854122472399786509038250374143560111488953630123209795351558476211805832771850249349825400705847134602139615227023967218178257774629344991607662103405080852226599931333887181672109346509154169289356774144708656286585423896863507511666207472747402932921576014233234253732289757252537613038894235294717713752134265119655462112730067393661810673622666964861689098783419275446729831430455527876292071313903544236446098442869875926002250973718302255483990326325592553653019068802808329849637763094572379928752362781517832329462071843762777941918841764258025829174319661364294268852608932916295735078893395295215039630379801841121597654020610715964590511532026372888185290976507334078179974884489452787633633594268767221952752507690344585689808482254059750288864523096568359151358179563107060735683685466365825284177420227984885179605548756680985221646817477864901689752098748639293456377860196895997296109274897306676286053283962026799503248239735035814817730229872882656419879677862428837135679330771006258581833128010487336635566766428412777845554718097320461004866682594208497173519901571114968770753614146005913117334603007715083378055088658299547494451395549642002613089459359194152)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [14318020388172696730525442357800960131483149827,3831672420585703273945420019742591548696688969573855614466540440085778290398537265,1388512247835225678711245106779026382825013,69726994908579254037192714381242176184670013549309893086265332576858820197586625481178138153872107115,26611551471291883068604057329116780,3288099321908715335158465963630,43162116570670403235581058788501104,8511596058176178471333381328822165514098563828789143497576889431960976101405731726291398807365233,298432375498538237910356945134169794163,42090562382725539981371893721193929223126849178333439976143703019682377553909367919219375181723418590627500238453,1229729234503449720368311358303895483477816529873115079578423905807864463507628778262675060421147633395322,27748455833808976500777612638627452,30830500683885788242436133570356862,3307908780684068553995091125887,3248480403915251002112605726336,8141538270703694148443032259683362681287707796082877310593,1641610017960585054228525227341877543417150814566218091842795275219851055887559134401460230707979343935585301298337766429912270481026,3248459852176353591022632314500,2177945404801116462586411520497713007830664,2341268976410901087159471533793017685517961,312388539069637331913352153700063979147,30830530399282434243902862874027661,24015403004543045903271312713066132,14987908427791193491983169240438849715256567447,38133366592903086007874649097709209,4842270209627090903693040945566626476317774725721678076432020644767804163587785786867574866989302492449607570303834662562,201928716485410461643664508110291627434521559792133686501512894126668726267183643808016035,14987908484283707950242833953951767473993164452,27423036036831769076487460338378406,196739780002063761798353350045605308072,24015571418791378817272311907100329,285804709439495551859429021114890135211,180786690877151461130339106219763476140,571203542291073097448546862599868875745681259533771751217748472110553060008907217389014092296385880696493,249905248999732953062303674019574163118,8511596058176056869279273016428313804972697211945963260213519255586957342585532998197405232965296,36348613544294975211974764958099122,68704889768535201986064597818635665702545920870373377569826483,26936753373896624423361110571656885,27098319412768532356438579984410295,27586176753566502289896292148356794,12163321420428110762377733169304316075284819795064770700988,26936109630568790988305223232169663,41378651200961074779814672329057984,1383005126336948828372125906501576659367258981229045442,38944762048520955651369154930255555,14987908500234443899661822215098082563570673348,40242836246230291163457577316525766,2700651025758472938690081951870983779821255,175401428183101427229613827673078337083423846737610,12163081962518817783158759987986129997195563074266295969485,1383005125757107670486143121417187425448680093708101327,12163081967999850429120689927180798771620075045264288130770,43486684641930401233451228752946900,13070103765463135331502226614322835946057890073998031693526,1484768754816580953203871984383404798074934614436521691,2700650360008570947729570576312198826993372,99639967481854775027659686119237736557204381254177331662563037,12163081967999850467243612811252960265038111921228365702879,26611719851690145459447255248676576,4600154710257228988105955778028643417919214064666776281438949576231657441111283078580824174011968451724464794935323829987,10055773132471304427928448477808183333367036330814693310467539922716048863751537592075437062337892697852913380,26611551471292030678585439728969445,24015403000916268444427422236157670,206045106079863439670147307086117807855,1687921509655001106525900213991017452087024,225985959965216786758992598853825111793,42188194438332046875535299961923314,329669233399475295786528078589718865652,875470296023690603337077613609163003635685504832145675377007273720,5268819102129108300886286182137,180786690857339584946068480707029903098,2700650360008323352466977630651960259946235,33207904660844987033341,12775265998220678804257770508992953493184820728499219539711,343615579333458902830439810956124038912,2971918885459922677766171333148939770034681532909810066619343553770150825169037058,312389269266093624316066273627577460483,354245508532341465924518042068999907076,2941496666928071542907461543689,1236409098216937038785345046812613154408076587588633381096808839424141653823750567537694953872267515307791,24345959509687686576260477369084023015339248351764338437802140568302597607622012086038,1256646908954332454492092110935390591687962512395548980737544800062743554600578324297830718539217464993559,2253109510309658355130549955788186998151845077622042933336103665714714682585077928630122194712,5449923915134700992836382887024014637318390434579848059340651912702196271844684103008619606991606175980693275,1617102234340319338048417453075198885603105,18457473108456721245229465348244772729321519139377448954058341206986547660677865597683896955709224,36997412994932974537154033581467433,2941491830929447007632860358445,3268310416200443119517873317679,16588484452025924923140155613040848153655522333480416404270943715486332358568726228258204318476088,180786690857339584503274565343962736441,197402040834368852134777561208724891454,18457473108456721245229465348581773708567512743120949676139175706884179434514288927549394726168383,218001829652820687655492902081750345539,197402040824462909541636712063574320968,2941496666927711191152442386267,679765931634228888660400937090100181152508705656584089797742231318342899353723452055728095203534774014333248930359186,10293887062478862660541640392114668639465200796978608453657695730491414178817076943383586816279476032359212967,610803251639605464994288477184710222473132548856203093016878985504481629613078768790397300303275419864750112624453584,2750813296480814472094906409337983418889340820967145160088260040204641894099321911155170239553329321730814364295111346957460701292543]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 10649619000172979032809994767509901123760899912494295140542542503537588785980665416149352981654675393722664449677843187940071987836777086753674855637725983909407665300823013342835546871099391122183583394054320821204128766256361069485435252995373948686564050011560993478417314938679961789605639580122637537334048439489988264371398614295986615339089733862455676265757901073202504019230895428738848560233824368207681727177936574516226961015716558461132181800734372209925726789985923141908474656183008846482695899488785204290535168910567639759387743674932915430144576037570616794407259576785760256355987660333426535781952947871262485638356829266512359843693725353258814505452065331179196276150288333974099013205126444312735755199201706144322010552327890893701364535205259873089073961430714221747283423289840862489644765251677478070848021587086628563114368560479053000230405134742538897405548279203873166888949530699350278318017847151636531754633512315213068036064001469183514078030109589800993025805321964175186745543576550335896471272023564845925189745851216218094647249710914450629916122472271848584411992518752896422414301417502432761341013243520369362328428075430881769657633194931813819917880909677172391880337984330397499582908488250780717910294405575930197612012429050523445776958849950850953380174012135822731549786365954852210927170865178981830641166780204176461282431332031354574700517612892165332329378703865714786919253986249852915871160640024209165654999996386102765627012153072272474408280083337629654986092433731423885357264218308349005179656712620297631664220449526575211674791107124336156255752630372449927095904507748963135349561929795097942028649174672558578089417612157874951072723255277446629105714075742743407342214750523153802121753616818238763352378760324542479201509375607764383529963963207664025970004462516748591839452544572909367728079325929594709097732538676997550648713756349099380910616973196434092539975092523464203782976689167302566245741639055967886701098241115814432289791799528937388777090880697532190026877859117572341838820690159844389973700063034659122092789238050167651189615042237333490275905262978858762086845351747250806292360574999654307909710376187633260264167962384152572274718586072251936592370157433680143318773069642895168050143619269274837248582905403204938018789995970487083193032187089153992961442159752515591892176164857909038990747039707233262741087410902948666572441699189352223680047677336739359226191225423139495538157135651669461744676552801710727346312826580609521147644612351208601842872257711530816003045264719802942114059406677464220417812737024610925193328259361798700257953748742521675195972481903037673963708051333436635878410843213074188417395846105587370717740592465664379893233890617126678801845693471983496229655624473561894257823933015200207934993524284753714518503255782836878925336118903616771352703844729676650709933057600201288546479648526350275986164211045981834937338223523060502150846986646909284836025172431806160100409689374038105160046901398334179541026044664305781382187022245347046309582661036279220251321685289421818750730615458068997271925820754597407483860726583389684568167694269575789)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [500286283523935351216753422789409156188106682880077987287809330975509561387088,1897368297337722770388894215023599395238297802097640192306620978254246361096955987,2177973983284185192088931761632634967271527,99393306982319934278333778195803825137915019929741,2236864449342115247333682614600935704171609827032789667115614642479199673477358126631666329745,18032293024267385567827521695487477341430115146659884382531857384034745020550043773205,24086193326660339994106163699384980544496773399,2253109510309658355130549969309298548409120207900506552253777889243810319371786306687597029656,2249014550538152438979261804036816176864148678423067964842861671187153037571962619066452060441,18423931274070397597332970005461769616724226371842484076653244851636306266501951375000224742287648,37683186348401762693251360901447682263884690254943103304194479877243971753035194773069873487912507818898490372379874605246791,59663484869456919398522626766716051915000634326997390501980649,665273915421716429789597668625165515786740829587064491772192975113213259649520539417234352140206792092140,16588484452025924923133821355346411335423641109357140912501258398781571360101077685388353538664947,24503042583965442486148619364936180,108527871264158451704777101985242936918648593426934,5449926155973402338043471814910393915705169760729779256462994713829378673177967654953941640269332543586183679]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 878158833362237246087717360274827235402632559765614099162813381790994802804206893721896525046250855588128108750927245079044650044024344960719097001231834579795678286238670441565651180177429455108688821766176501670667692583583439547464388172049032050106113952451026045653286051051990528729091023515177050901312829466425935333896567639201351516329158620231352253906152824131289139720118987890141752997717493687349059419441157036515586563622528573710915165156038304430068478894457590126524019149984830966974121064426774298558867515654640264849033815010427093274488025947011659260605862781891693997398032102989526591810599468827843447126923128217715065426284801775901922028944724096032414840540505511939456181371036563733536313876184549370916683925517127743064173397986084197103802359024574579172360494676147179568732126198437623770613197933896086066006924296809127632368570323317665605340757892201038331682125227569566973435994574341130884576257871454090739150102979591254774342509030819950981891047335630218016155527661396634416130929930801782211004271884861079004937760618202190605765252138114425784502446256584948877882645867577955096001026088390070166374218838353265798435357176025208957537161494098987811767155967109345908380419049580275216989306042901311857079357466317919359467787508247351425969604529729741019262004963281650511950226000801153763505771130940616450654612196020741633876032171070680860443403805232086928888079009124602389637047213743679095472989246954087050352534296352716528089867347017139709106398430107980257016775179240762880450111982886254854181835308117879902354580513709401108055056695444945874094206908580542879421184944691205113635668953794773569696476510743321236742809621818770238674091367306903443323497239519900552232036218798085039030304530156886559976713974658775402680314845961321686374021807913427114692129688704162222256915956066003335488356905652464063740191822058107129776868036332835558020059242729309457930355587578052855298116553149499319746220001092661548286779214331993590814674972521170365361543680627350878021098933352919895538241471514095176707071884744234953043512543571922226030689997341314830017214534708962098894090811493345373790135972344140194649367520146016712675192319291607245818277046778817337501306614524089628872335215762382662946891481658151452045930213917821244980556448467107690300003920075245305955056664690287031424693465425436211992174170204211311182581913608122912207081208185162045610921001042673840056777651391885369613181847162343788338075003588274972474598247008682383705350173315072218884941406791327324879031868692139945332323874527424600883612434279880212007502662222290677652716672922469673375308588007175011784074167066760634660173528861241657553599705014430679780069148959223374826296238871682340)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [30506001937267399659755852475968049,81210194753627493870800496657020089329845885794546981281103597420321620185958691435748093154304305856,24096928811579945012406823055829699,43242859934308968200162970861480645,2996128589506657035234578890194256051795535395100938821064159018107820526122803134515086418548161663410231773718651185888,36348465030176330060011458282924770,204715715834672573900997509266607876855,5437313149307601215538524859174,665273915421716429789597668614309013569268498424919321322784315860304045627424744001690560509076494723991,5449923915134700992836385012062684686266767932533865474897408533222316090221145063705092666250696544936373224,127330231023942465320572883375915433168949533531226397159232649955194389260727067687824363,2444758020083955891305225469388115020262380,13493363599256270395786151637010639859993577216850539475062996975861919332592760338605792696203035791785847064664680229229127765025991679]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 427228932807533586230826661426284705599556855764563411775639061590147370696024504857113164886284304164851480039163378053091837623855933611701135739584038470069415894872083257136344625164291249748932895845464696272805910866910558780612425426846212642421437206756459212295082180517965118598051464009758658242373241610517162135183341213718839755736314038496684818103824074821224126846191467532947926036043621892973168023546543799779744593612196087970684917535385636510430682132565540992151944595361727904968059034922936201410823456352577490026067457204438636335218208863672691882950827571053255710224149739685120273688945941976183499599679315321456121739322336157010432016353297494858445456573966570394541156367137943085495695737491861436990247388402072777946989988156319348679024383247131664168879401727512487362071648376352147854885242483525364883925378912785698943050623058579046532008141844588960814591453759547263501922444356935058722769330570899972755539765709339137982753184868135741263615874245841849587249421673850201585741065701626582293741949581107281346656668080961658931537103001485971377731203848509548425480739958295775847615617552962207711960353332364927102770614906319713250366205694085206443845388482376676048487865259958300006184224370602760969258649129148622731413791374283840714056345703887252356050818885102082821500163072329843553262977559878071512365737182212174119945174717488473582477022703736649914301770985949852058696569316002017809532515906549831882836962514344951360296696840385354022447543690809550809944881807962423754797507940948032889446238503891782082645717685528283775246357818333518207059108385118330878439836930775976743129530352377274771788290480068911755573369834267059467621668017717059625760496927993467242805660923567574843130473120164822137843619213430497761376156012027789844438857115009278988647488320938425782223847473639373107881003594520260622680670976179864944985291024505743638576684958913019354146177996971836802750166334646548758549550900734330300501729483459623917123632424342717521723904703976446998625295123242905327658701198294283681862820950370514012397628965726792551325462760533827908337999081324343487610942809996876383355550678660490013598487656060493375397285868887942625507719718574560397722327529928493512598765256978997253645033582556874644977718170886371496117111336876680883310635278045898728998826267379111080247399255747757647423736918532533887599897389716520529475913527053962575652675973103253797250742652886781088420356174355814804060408019373269372933415091774709125382879701534009902604901015904406380889950485589543102674964251661187846116289005337573859753074766182475255422608404465469363502578183914798944875130797134871101271971414492749645747700648302954842537472630326102823218421892495302289137412)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3248500954916242623680628403383,36997502145960387247928571922230456,10348721929557946407712505632402277769360354493,1210126202607564536792047002361275484476246143665005279269878724998243040389934049420256587219,135891462873202791858570272017087122844592845609785777814146913114650174013237995657491978195223195093,571203542291081249072439786256065985671130602581529915655371802476062541624745718563646680667831889145304,353595011656118440685056017081438383577,10294117756187306974371845513927379191287906136956549566263559154150066902227317778972327282228105458370489821,3367464108536527704703445380576,348267877170094058631378020885573545442,38332820835930419956952487764047401407429852334881940021770482655949622525691145302009984652299550539767804440035,38332820835930419956952487764047401407429852334881940021647817155589562408177579930088923796443295834048301215204,38332820835930419956952487764047401407429852334881940021770482655949622525691145302009987070594019732980133637605,4679299418448537592401426729009692554617901896347893069063779621087600405967913956966313407160345972707536358,38332820835930419956952487764047401407429852334881940021770482655949488693995370598054116767741014434713291566567,38332820835930419956952487764047401407429852334881940021647817155589651638382292958800616151628834738849661955560,571203542291081249072439786256065985671130602581529915655371802378061219951515441086194793712086797102569,571203542291081249072439786256065985671130602581529915655371802432506398496566700703086776496907404553706,571203542291081249072439786256065985671130602581529915657199660777292977183988252252408687526334391496171,38332820835930419956952487764047401407429852334881940021770482655949622536583504275768374728352221092709723647468,4679299418448537592401426729009692554617901896347893069063779621087594961450286650483850585780596249060290029,571203542291081249072439786256065985671130602581529915655371802476063871339539145844672218904047799873006,571203542291081249072439786256065985671130602581529915657199660777300952957611153820679518847641099283951,571203542291081249072439786256065985671130602581529915657199660777294306817652041118827544082157144223216,4679299418448537592401426729009692554617901896347893069063779621087594961450205520845435683950995280702320113,69726994908579254037163059845711179891495434885440663532149878231941228205865090085557131631799676402,4679299418448537592401426729009692554617901896347893069063779621087584069091231762457777482919686992979668467,4679299418448537592401426729009692554617901896347893069048805805081077513842814493378107750215537825325100532,38332820835930419956952487764047401407429852334881940021770482655950023955441595535421043249447168077862816296437,4679299418448537592401426729009692554617901896347893069063779621087594961450043221944852478588809583196745206,38332820835930419956952487764047401407429852334881940021770482655949622525689151135448232390829114246805212737015,38332820835930419956952487764047401407429852334881940021647817155224186993400336329783176504558726687605039148536,4679299418448537592401426729009692554617901896347893069048805805883920678531456547413385575915243408434769401,4679299418448537592401426729009692554617901896347893069048805804991847309129785781685752564676633021548441082,571203542291081249072439786256065985671130602581529915655371802378061219789216540503432135387354681683451,38332820835930419956952487764047401407429852334881940021647817155589562408177579930088920168780357245824894348796,38332820835930419956952487764047401407429852334881940021647817155224186998844854200518191919972720406513062096381,38332820835930419956952487764047401407429852334881940021770482655949577924200083626765805495263614751292050746878,571203542291081249072439786256065985671130602581529915657199660777292976940559713255039473608804544916991]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1090998223459337389795532009395360583025159227419919033263715102498751679932358868008004170224321607781798321114528787243622788795839897332550709785625649873024348559656424970281769638461427000427900266801612100817875544251015935471996925227071414870917969922805729787700113286122780212440108342534218315571068541335627121003325471414510862284563050721458900080922048208253813779671747045847720567103379640038501222788939916279799133558068653496587512415779634734536078995733486161500533405202933223904578740205944665243266051736440082299455751949821720873997370758969007681737862291773334979551895728066804824405954289693168489113538520505773312662808285500536777981996362612669359085189187046653956308350628561689292849228899273762825429187250461951828970654681117632252558592074385229044937558078858711237218164017753562800374600646074820478271480774870760076490434386564453366233641100643188268270696894671640325925347635122388051375599344841160613193215678272976641428312445663331766049916713003945197263058407601127668431723967195920635921186146743379670707591362613111805258135598573718987321258527715620366053344428698873299681056775078874865806843281051509807947592182269231900956382558149674811091564742840652988962956539776456423941760544100504266388526070022415556596915148522306479249871095766989392273558199170690686515580483555294229860346965930280108342072186434320326503523866610000644443648950478246211879770447679436240889458072027823789692534085330801259109428739914660778375025701318721013190214259084478433034129524058537382005841243265288161802198880641211481005043928606779814265808958684961613277983062559128600666375405316754576630962529044801389743840997248112871946405335603016565317365392298086830110050451042431125652012916805378237580398661892603891313194735790903475267680546109769805455733703568996908819193097899271124530431639286490065940836151290866751471798324782946691157367308965264940979731557831746673215853970863855502709499484534564825438789461292614518246294534311259054563586387192748982756604823360831665825691878106034723971529091247199138076550771453024023308337888737014938661134633027480673665223749272989009963535312022600236058324373822910614526565964496109144662289479135238826154098314649800095403517003363136702413299687481252159174872191728646299614809063493322619820801079928578003652694063345471089928380159073671245160961270220915462772457820949547313361581625303821045306329326216637188053090200347747791567210021317806107262607980776531640133925029668335581277648427337099602212642680495160563952024881150252441086876586429114758586825161185506172667759229113914698708750229871018499267080107727800084572926454689507927665005802993635501569576454369866698470111504560354485371791228511630277445825174751780874536868663441729319765325194908153852789044573864041707561338931131213421815174283271866813)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [38332820835930419956952487764047401407429852334881940021770482655950380761920254154656289987231067539528707321344,38332820835930419956952487764047401407429852334881940021770482655949622525689151135418514576036073424261421837825,160038985923259674363252822975713643098237623073631513243664459032217889608280293554738666129606125825443040615143132284818659891028043083266,38332820835930419956952487764047401407429852334881940021647817155589562402733062059334097712737797442518753848835,4679299418448537592401426729009692554617901896347893069048805805883969679192049734016753857605530535910813188,24957435293892099431301157162433159211073814782517482361459619983243378786962211427177500920255691658607079196202563690147333,38332820835930419956952487764047401407429852334881940021770482655949577924200083626765805495263614751294466665990,38332820835930419956952487764047401407429852334881940021770482655949622525691145302009981024636611951544397573639,189559041062657358104030329171990982780065943734679341871363495995241666628765561795382294328713701929704409186851907159569051145,38332820835930419956952487764047401407429852334881940021745962727295768303957411749575579705361650713812866805258,4679299418448537592401426729009692554617901896347893069060786465734346716791595109323447707490494885165903371,360820133009084643131700931854657041610490401759601605913876028666469764105589104067820981149102019228617494592508911789564603916,4679299418448537592401426729009692554617901896347893069054800155027839338438713945887056418923679974475017741,38332820835930419956952487764047401407429852334881940021770482655949622525690480688012092194363098636237664267790,4679299418448537592401426729009692554617901896347893069063779621087584068426617764559274031889950586041380367,200727544703075223114788996453923892753,38332820835930419956952487764047401407429852334881940021770482655950380761920254316955186942330661188442794339858,69726994908579254037163059845711179891495434885440663532149878231941228225676967598101401446830419475,285804709508811731578673014104212844053,354246563187936337726579473214343556631,571203542291081249072439786256065985671130602581529915655371802476070517479498258547262171538665087544858,22123733203013410254319563146368901555558985243,344805887039287623527398553364020668195855148468907540284569215128258571664707641813279069989956021140493710613655069,2206991150852183377727411586680486613166842018748692540958,360820133009084643131700931854657041610490401759601605913876096102539742028274248336983584685716746918599101471377945665942433323,38332820835930419956952487764047401412858269112493668060640707742140865584718578817603494174306295839788294581804,194748527886597060954438363504550474099199276330542,329669314529127012710233048909237202479,38944752128075679929735560005955205,2923872924840597328651607569360796778835590,220665883797433188340466011341791080071,4679299418448537592401426729009692554617901896347893069060786465734346716791595109323448150320458839145688747,2700651025758472938690081447459029421305557,329669233399488596627487493281627516630,112497825749082582939114511650876170894565322913915353217642205,618778016708024957089659297463383563821025063693919236672551726820,30506011845625926518957323532906230,8511596058176178471333381328822165516709985276268967679473230966103647720501385328408140225556232,4753998062509238268276360883979,1595382863628683746732840535666752228087485845148380940,980516218044207988565208051469,11585384211804479402005088160121826717674814720244950297909066099317847965012354007875590189029958445822658623818408608780897821250400017,360820133009084643131700931854657041610496867325940173630216046988969641492001482086625730544196205164518142502666058713591295764,329669314529129430709013854405904576277,1604408734238964923575778960157139717014373053010915099,91547414300,69726994908579254037163059845711179891495434885440663532149878231941228225676967598101401446830419747,314022468287942000287354779763076312329665350327352852658343793941493320726112021095433522993312601080625997996470058,24957435293892099431301157162433159211073814782517482361459619983243378792954002630987730531200506029791655153646607311941438,1005715116232742672281066731257608178931999546585253568186380201324880349312217679355911479912937122017165,1005715116232742672281066731257609172850878291826347013634832829279944547289800256881046567274880386051994,1005715116232742672281066731257608178931999549397542271198578167663965814958480148864440381227750316421021,1005715116232742672281066731289271513963473133608562100672521114813202015755282538505258989662245415399421,8238818232178627950955141824382649182472878578671409464547322620642967984829540249286364334429793647568465919]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 95464959744442240762897340762043973363205286251547297172222688364627547767772186604750749928564856297676756350978769884288953896106919679129512921281323189409701074832517904200944649188163741909380275253023225222017969186617470682275623710016619580963273059242175573165473566379417124544166099491878316514470814861040128938622888631847458891683258037478426008870687967957945924486407603816605511203023107724138921875266911096329074664670366045088042463385702750116754335490698754282300029626561195157325557962733162300582678757252560882890543288521657890508699884628723844660528133645683275347191634838447204730834365412723135108873838639468560586988628081832176827515310230397289364926672693901092936547298500463691266659506648916105188020609121396934631130710769685652095135290215027085857180178249011108765459131333672367136814738681970746950987506573024389954585955272711854896966177641622141610243753966202299999454856240506729087007152916956272687570344334935453491081088198976489056709272701770610443723093470742057228378778303369240250802786278418202084102472391507655886685540478585564381490083842178870406429235571744443686085723648303105908180826886264449612829435817367666213647362364559824641201314493218495221570524225165111799589138560912769045265462878210392237128873833557520492468372966422825594090130215854129203835907009160231050881313449431451728814856332331733922320288568679851908853265589768862609699051424447115711031468880538511161885950642912926762215278127649638794701410612847119196598939452818354390892716594274650242750202900127872196030266037931287029961664878184516057947658942279222067019784991787034386948223561866139928277318136879596032147190039629209904083342903868293445279726653138647582243178698265240263750984057985301171003972598570851110128201778827418052598314313833085323258049087921529163226021941557995150223659885786491131452450323766498297619107389351898219531173716756240930351213251224598982119565801857441397223980158226751245234321780381657782044643054108127331341943468233968442062712000552139494584368070415806601523409269240987119005504574852196875381889635288402023251668659834218643815301702284075476779940464992741698132411618674900671605023544386119659979114672683296494840318858851715985328001856916030433866318461904386640817947188186352319785920713916324684962491333285876431850826938406620259362079181829111796619409840993672141517912898996419585776297034842256071352015609036449600870167220610619024103666673968334652492492925083751991848160260528718575931445447356226599315554797514600564328024795903609508638364728319499116998440201520166361423009801047763858118142443530996383392950011734415467982440954569344200743255071451872711213377639279702627678887222949349996826899277974839796266045745067211186881544104714345628767630870983459597607912177585892578626022854561878887430983498783452848653689897127071010012435574427365817724028958952797558610595032402308195348437999963367623291538851859135392799460761581402416647286)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [10147009080682367468986701647501888171463690433903726961453847329286885938805478931842140096377319833609547906,40888108580345337368692479655637788665111935357415644052131147605233574133483528959228499050141702552894484623491,4679299418448537592401426729009692554617901896347893069063779621087600405967913956960267892456416707073913119,1595389806252153703421801825166832420255186735115383140,1829385139413248307017654491637726445435892535339449899463265421601974955517988408100009390441,27018269284664255518025769112351082,993840120935509539604862336387129233555612997765607787,696981374021534847465200782327642183872878,1039013190695319447478446703375619416862897052457230390373355444226577715443306787562631246191,362783067072744467500753336566032686750032309768154638196815752933354931007856,2971918885459922677766171553843264528239654339149881884309364618026705674870763889,1069691426925276478632840245618,7339766774710519918403701429643378690131350253420977644403916229165390570907325690833581040401705512992878963,7339766774710519918403701429643386832314804916333657164638735422235067659384098781027417630247934748876976500,4991224191936686690514218707963597249159171796559526861832415479154499921660448575068361543596345650531381621,69726994908579254037163059845711179912888199383195383230244708074322055761250994400205412259239932278,4991224191936686690514218707963597249159171796559526861832415479154499921660448575068361543596361046378525047,3763492480380742175149576860024,1747805223165612392653747998189517231206777,69726994908579254037163059845711179912888199383195383230244708074322055761250994400205412259239932282,60127369418428579171563122111820779781743888727961567017042039363680801482609093926957156111845539070429437735291,492563410275766920573445096340035827972045936459488123533298249795112795286851826752483823863823899666004597561995644,60127369418428579171563122111820779781743888727964858829625703905260249191955254798548422844678303121552552604029,334955385490189003724328793338984764744596974447948956075058361182074535606131030993600014345703346789265795807555966,60127369418428579171563122111760071387004018149161537922823192693873174769832829126308846912913060146177565110655,7339766774710519918403701368949808956185936589246399250844760284715521147513589471348902455832357511406662016,334955385490189003724328793338984764744596974447948956075058361182074170230830591948517531321420997767623342853042561,334955385490189003724328793338984764744596974447948956075058361182074535606239924674247082242629176838378256567742850,7339766774710519918403701368949808956185936589246399250844760284715521147513589471348902455832357511406662019,3723869935315049426203943154052,4575717769086439512511479329157,60127369418428579171563122113702740279229747220080999829646711600515581608884968647560659322651964431382773608838,30830500683885788242436133569868167,40888108580345337368692479655637788665111935357415644052131147605233574133483529202657028375218879809058272031112,334955385490189003724328793338984764744596974447948956075058361182074535606131030993600014345704379878995916700627337,329669314529125802308349581039601463690,2700650360008501615829978394264931558404491,690804753951376644110224016852835324697380649839807247124856670447221552597513296459236281949627109227654161629294988,26611551471291587848570910898631053,610794833435407353239317048901401494127702490069516270112738392290805093468151785815449819527656009566743666836484494,4519429850212745938472944182340191508091967214190315335038414697672253161609331967981213019000236562095330405846807064975,2232718760293620693015537236132596564881151410255575540174488215748579361193538188358506819984,69726994908578258965887068188460556121298981876681121974822811532944981406699435667016425598195118482,41657524977319447509379147341180510025884494836116,44045426392710527726037711408039189649718066621045117909408694905574922376170544796327677106256540908288918186460299281936790,44045426392710527726037711408039189649718066621045117909408703137517058353060455865558653386583357461524434885723913814389145,13731926387110321368124134350590634615138937980970755174811,19536009023835409468170510617152544323515334847855409331502009157660213287760779211657133728827627759299785195869462428447513983777354140,2218308390974284643887036503053943533212839706131588971454438675101462903370464020015068376160758625467853756677891150462283998671261,69726994908579254037429881910955351060755073008601929399842357090119608155385547431259015673156841891,69726994908579254037311299052657158716631840222581139130720212732903002168736553889579307049915888036,5308433183386240469683058160037,5120215518397971807012783370662,16588313339014012729938365069752672514028995841545151305005542131625945285285801787250146492330407,154207973622649109478481197839203611048,181244044937473800445988390233830422494896011620777,74559475516588111207387283848088275671777255652391877627074214505167047203498537386422192138378058449643601244586,1039013190695400982300360888794948435419194715941691966334502873966693343307035892505992278443,195846304571209691234776208689040940844425784275372,21294430418506025786934206514259845258726553107556761010811309,149835219634793191155165439170631664095376894118390353911397448935005866206234891944600246029370044846,13045140875029374798484305082774357634208591039483286794672,21807646311703737474197002438990900057666056883267058266067217011995728010528685438346084182073643001308989280087649929673111657433379249,349989392016425210086472751447848120893941819433914822417116410240763877544658522516009842208223050244402639113656574615568363954,60127369418428579171563122111820779781743888727961566816174783831307017039863832384311830796570164847580333322676,7117774803254269292195604666134201321483015971142531738968190983156153,1113240908809296669176996273481075705912712806514758490158707188145932300334619243576912238804977135923650,40888108580345337368692479655637788665111935357415644052131147605233663358242394808089656179747945264943053517253,37684225300501149222872510220364295607441649352061909687974294870598792694800452155646529785774319451381165005894733317386694,30830530399283614961624373072933319,351589486519064218131366043956168503753,5013510074847950321136975319711404528066677117098928868747691324547357067001169795423876265458509806883928747882550768076,1256566527356656740381084018784520521700050494358661504379341226812204833457966266290337146278105858978253,690814674268660637768638275663859065394808697017953538084665352362113232128729376044080198366655360455002467546018257,169715754083246156507215935200038123394160824192568699760554804876800791431904537729276524858865115807208468937586027129767275514945113010642,351589567648702632738011704351084687827,150110795337224424820066317387017323618047358794540813960076582677067099848947833404122432086159176152,3179096515494698536036680708569,5890275649404794723065661713245713823113168407869108120193197804879295099183457357655281604325634662677459453,5890275649404794723065660984685581928089017596906149304943995591413670015674881182675957982145493860083675647]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 328735775746670044622243830403505352280745561968105098077358070939359718217864807864330604567149811168763924341953428088833056328494520702330607713063298327793217076300513486683769463019736685997310470784691511020382369351409407005962895187847390880241082330129291784036040126741722055591493668389607510837978240163664362994371947876532755831920556104862663585037276366246466955610546229732103505431413484973899849091039763268401566054127012668570592048118370075553139338350469514929309637012599756096890732162619333532926358188850555266901629024129787063716265123257038890832746287760649002764739538697686354564194694297423181679198946821886428430125528094697937277664497987984673293040066448822749832395306010978859553409773727875949140660740247148227644599678526761143440121590293321021666085935813732941089372484014909990452655046156727348680313468842122794253046590215977123160659827315767168977729756280021166519126988817790012841009156434744755873109500804986888752894056363719514908057285472510862295339370178671624949076727248742028393988654672722548099299265461809049220965420742338153826144943117874522720910965891294770630841942858469153961898617503648819681148169605816601065854067808414772808143814740452062968777922717045710559707977865312217610927369373339863303183268754730834113332049280590280306236683812662333099489612783950857514986700999236450430746652244815023350413457591837071935676389185958712378907188763581628854035347341799187833808930605648878914877395054286964587238999061352291289976024869342321855971124774213556375041671053584206270959858660268206479386362930419196906446618200665480564737018679544058611661193014118803785220830279721790359206081192888439043060359336143286795232103530225718477383945197298395416763872630388744259076568727540999391183040075562583174654516587334468101851719981005282026628935223959449345202034164973208555705610905992299598374215628905455134969275464626536544703402463898973921525850407822634794358509726684763706819598627002505338431588739724842491379924058502342072735542909799476201240086029895324982036747452480510972250022135717880542038799453572508530072968556158702831731664874337140895340683224133099277911469082144141268366440595889354814832468478327471054100638658935069032080828719932935919701664481735075084147510815315333551230378472280762867693110949725665730461314557122593277003455052122201144613819161347779165480590711118712544016836606763002001643364972580190150358731648838012967217020362287351634393118963858197000188182308594659801792344173078171667026979116810667982624510286568197294063207819832310678086910190829473424140071279449393414500591578958275571426314132840383183251117879008920996890708742524304928442198080830042121571120234261163136156987651742020550834119809404488504936854217496762915674476265651649836172959104634880686096854274658204694721716201849953223317241706357324503960210730658654425426608920502062260426475379919897696416214490962354185927037449523638206424095822908492919278855361758950751808806848183669883351192344748110243590927390883021200856014043305422508183965749184806905988430148612863296403312184289196675826)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [10714348990231509966298582183157150811805422604787468036508987118118939384043260638836256353137432,74708332748519492107452035840741164541980723605037454280726833839627719253278158353893945328617181190490819769252,87771946927976529643918010575378530758167608403710142450293847131802327018874278505554095519442252719,1039013190695334286051438150490987001232734842381487243356553885658195677989365023526011122608,5890275649404794723065662927562003432367176438270342854511315413735041855063805811492643447595674357364536258,303287275772295241033021847121721962823949551890078322883406782337067640175998333502173875310956178360868882210611898510697673727]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1198623474254107082228839271768599353372522342222427873113819407502262114740613995426221271526877228465205388892178547938557862104241577392791836941166089943323561742133173183706205863085022259694695478859018910616995013432123549852236452632567223507662592326615969631158682089718244809469107891231631231180144567241699060526461434161782876905271354730017995424956991543589915682654403346508644584386078800634554332529886481528942213596808637433371768537118555019884246945111303353792993209128185033737850693046835790731729280458905849321604901687980296432699401498288876487319276182295544948586025408073588807652032564981008578774411331742883993832280017887219889115083338216271359361872645538222562990602528328055791508104239947667267286068815788452112137339501002354641528779653515177129848658475355862941575992515804939078743616269100781582352537450734311612883019308672544500267507092135395697909031073099609624044064263041636402475515479309521805075141241200460019990255619921257166625339045663928571976650545664111497390591659607510491596510825234029287305765340120767872129805909931210889560974250326886192109146641935056591046578513510689672676622097879115018276150997835589475291053356339354036632919365400586836982334577212678056692262098258127426542826788557277515865866932418817335713153047113647764693586203258524206438197630846702792920065682090454167080564692848109920995742741102374640922773160795752369823328478137777073886707488931465302209257603945724594006003910344828154444672017946266361463391099970920326491474243804981820773228619707255233897797839891739978937341514902508573239989952697196983632137682481848846416847313756413551575704228292832259392984981859544971824730934885875548899414235319195988746688823758758925843859612086574043279338929282926186611709629808097887910499940044628086325560168978335346379958707309100345331469002860289193211136150994318113614318931668805788590121244567259232472709020614708254109682064129472029295823847127619782872690338076221506619714878282118171034184503896712999909687354455450164229230620654066599803500821243578358565760341671606598368393866481532160109245631763825248476275811041802052512563985186854892168570823050266260258473261892564629776380850681637632299885531058357953358652361237658715984214100787565203836688369469086294684417398374877301323838524066399418713491443908079269477384345358040763743405035274127941309001278430298584916125191861529935829427182102659883796282712588309327815679630360798916145495332082476495949663159448021080962019617998583829565363474956405309575229501928265387779249229173011930081210931577978913410014124550171476545235991025775395419490482877591894085687189284395527155957589109762001406223683808159503645758732060974058118183379783454675300893364458)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [10294460437132860178416060802596306163262458760236560226010531188407140517900629831224483836339775855688954909,1077386947982432403536488636339044979450330373513647909719678023361257000785041018173146802016218719466527,13070103765463135331502226938910752933639117512372444574752,44707944968897540586736610367945432476189197513085899433135118057453304468233568487684971368494577254792587982093420761035816,69726994908579254037311294528313911607039482961471430863057881695651483713761187983413865270200087595,26936109630568790988305232090543247,1307903929471619868932932395404925636206716626560970219300413466567253342778574211317059663161,42269215117471162128214846781699386,4697656369089957537028034847740512517569995907307094460646185150267160823872313078116318039092219013161399611,573444380992426457156742535126383643752190944685786158714288678619670965534690572384510742334704980178236,4697656369089957537028034847755338428452195957524476643045356719763251161247291576850925036949870572824802621,571203542291081249073654124783185342633038428639873808639931360607432185581315015504134708162651932964158,571203542291081249073654161839367775665720562512828956381202996494138293851896458850236377820038881719615,492563560655906575085631334920728014982076739174187584760823726119823079859877379333650759995357082499854894498952512,4697656369089957537028034847703451812008477392509337772256841976759873599405266495088439146110686317106017601,573444380992426457156742535124573398506383941291107471468683762167798469064597946035730274181093110428994,4697656369089957537028034847703457239983570194696630594624265780628593075175580458388175946595099670416045379,573444380992426457156742535118240797716415221221538455724499519168219026995434329392371527392677979075908,69726994908579254037311294529197389059322009427542668947459514992826572936487842543619630578066896197,1110983119115099467690528682449239670161282955769636562974303982101034001268602180689280386012977893061958,1110983119115099470177266518462419230608823459087814569673364205710734818078111433010470399228169630627143,571203542291081249073654161832130438629322355510757493078500859921277045427916837936836276311344753521992,69726994908579254037311299051663307242693999037190534286552321067750042476744018225635903561688790345,74560025954015110123204862362014619266487881395083832414827539087887280284476680592214286837088983935255708808522,4697656369089957537028034847755338428120736884997067542077695193668162027224012203023746248991592687996089675,573444380992426457156742535118240797716415221221538455724499519168219026995434329392371527392677979075916,69726994908579254037311294529197389059322009427542668947459514992826572936487842543619630578066896205,69726994908579254037311292719062517273973929468174790102309321488307973313127374866889115146557437262,69726994908579254037311292719062517273973929468174790102309321488307973313127374866889115146557437263,571203542291081249073654109956369834735821678480944761147981490236991138847615963990578588136030448235856,571203542291081249073654124783185232205096879990853209683837564175024946363571460777949825562264352175441,69726994908579254037311299051663307242693999037190534286552321067750042476744018225635903561688790354,573444380992426457156742535120050932588200569301497823603344669361723545595057689860048257908109488534867,573444380992426457156742535123668883237158957163381422104397184320102036527141183855356894406418869892436,571203542291081249073654161838462818509481502326981340399296527124900598817322314764890157167092231681365,69726994908579254037311294528313911607039482961471430863057881695651483713761187983413865270200087894,4697656369089957537028034847733094586853109010549644206527862170494692842435391610608385135451197563427992919,2662033695954489868301220858549184413835994620340509883321947269708702890447298600227219022726699419111864937166121495670662921041240,571203542291081249073654176658040989612949439118312016074498659401124336787782752157496550944364048790873,4697656369089957537028034847755324857299675706952978348606768268177708648591843076342073660723440066710582618,69726994908579254037311292719062517273973929468174790102309321488307973313127374866889115146557437276,344805887039287623527398553364020668195855148468907540284569215128258571664707641813279069989956021230565703161066846,37159860451947081091712515110778207,6037059560828159299808753036221348894162230182093497447592991024927158302841994873454126633791696748245267815,2024940593141358975822554329803793031497680156438617102661809261050430900558284938448196384105,397742645635668722782942573,69726994908584227391329349405073288872471034717991470094533511097790134763481103016591031607605966190,336451048447956987137387681542127745976111979177040336619570673025379794115224372188469509471227722842658928691910588299613418866,492563410275766920573445096352468908882290602513413122947777744144195910104911668987664243642943153842976464958502270,736945747171406164527435821592498788689990155152726358783798287637202849100090590088959973541812891661774,49455591922304280984033321784204654217248405915058222369322491256203015452541868746939410638700355751734277158359,49455591922304280984033318799779420309837210706980615153105425714376035243071296983475564186572114300068157306344,43516776061730317943476581811087492462075676696262997383843425194217556584796919775481100101497930347381085279887183439430523003994766507422930721411381309694709689270304685880809445089355194397017434677954442540543]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1809839015997491267433566608554225901219313847877648748667391597962248002123049800426127286697435048974691855627810972773758257712610099766394532922896410315665673083623497563375591123870283590503019175669449627264836412423935744369367637917742377243656026519141948988028542710635265356595148451572719367915655613627917180937860240517420975498774838505673614287905445677292450970799995922373496047306244065059647609484711224834057319418636760690515408849557347528602219687035387566928441224393342317953222257363491565491871284362930588085257669674487424449854506907122185314674125431542466797116563774240819298367662917428633659296299174158234411042377212948498926989667019298741909876781853098039435732241938604960533938610645970465651314739543136921986853512772640612198316638595176149037015773424267870372365802646749842397924969519479191487960811955808330696313677451228541896398951361985380503064950549667996615315152632396430839818805943434949892127605520612277512582416838556449436182658781237312524335309154656102988958468293462559352349536970044788430682387361239978717241424107638821130971905061172986008173970247039943588715278469820696007614734493968930112189559612940638525344579171915163626282561120279436074222540179511894518711922032469706540191467480693693291572432592269614616485764351294165495262658111424428906824445182399587704554949095398537956303952652771224118082760521498661820240132565213139525416747596721269429185199170836023959401165028655741594132606621925692755476270700032768422850095214020797907344646868233383450706237127431384466282606957252628078844274065629736947495774786688439274892423992489178009060214310941127095783650491625306927323610913792439551770116530332835500753833312378015468937332791652263168370727159832979599328044439112459532689374999374493093930730167523559271010250105478433659629936667082429361319704641735452881617438862849141491243937804272019478509234019127605611611331327852332317084800214354498342985041655778058219936898472623291161335151230045284255244971193741511203144832039649218647498018600722889002876159415414365868360319773624265249338901096721691344228757974842023370494082830951594963763575145427352319609716463514399171506564606874041501439953560862021672157812005749891499715765079884743802496060906569936913784854633381644853361839334772144744165722647889371726888211076219094724551938374466317499371222083466065245313113691577898168675158868073648239438569802401374985412388776640456122730184020006225871153089069664159826982387142600388752014151005120889916939161348076195975258185276018779909429541517703851690268170009622678278110507866256761645986976974442852238695683739839383580054468808160394738842129170335068622366087741857004421466909891398732943732133710455896676199438142786681010444506360823711277148701958646086994943711913360508883917521470062535054661038698818702937304170181550923888661941697862924731023756736343645046993122779178248303597677959579034438103387214057799703040603254897657504)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [346270140607149572258312223732376188484,38332820835930419956952487764047401407429852334881940021770482655949622525690480688012088566700033925234995345302,82375425232059428189803475274203189298883527175158766156788078858426238839079954286269382405002568693333880846231,1340496505092971646313227526419475686783540120859625199310591713756923443574787598615994021791,42090562382725539981371893721193929223126849178333439976143703018586251423914507057285042723383303357475674240928,4287252296636007280296248085984790354391271003932776038206790345450176155769866521786910756609917381824795108789652141988,402582038136814802204473255,38332820835930419956952487764047401407429852334881940021770482659969822594805702693645310845541209954111809763242,1959755441898655414727706804701959091405248606503959844386848706557691608573952608906305353647,2776874275948733436689018589625110306502576,106067228877151385419309299435674035805658289848732960367654835,360820133009084643131700931854657041610490401759601605913876096102541951911432956214847527141468701247105902467141327735977260980,44045426392710527726037711408039189649718066621045117909408703137517131951765476171654948427680343561411608392015640906545077,4287430837577995105216533007991974169760416212170876678894984194893579416628597717038556866608675665729092305302587553719,1110983119115099467690528741751072843247303581379500925894791838673859025731806945662215196493110300489674,69726994908579254037163059845711179891495434885440663532149987126288274222742052339561471105585756112,114988363820762837567218544295926675412,4679299418448537592401426729009692554617901896347893069048809825191921866211530706627506735525230424753289179,17200721430230537551976871223211998,1388512245806747006048223833683841372305379,2572472060214820866363580946261566894356921360138134102798054685082809214465711432760708018134621696246662125315546003450,4679299418448704474562615617169468099151732095110260353579707345425709537663685273177884749197129346063644670,1512256993045231996749824410991727215128333537824847991072283481573101441422597190650220743574468639589197483659275891881768332749781807134783487]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 36044782191822575145079313923581294125732013879620241149641638571282572704609857431476748879078745355776313893973826300809122310254879898230937505972048401747844879260326660793558222372964509537995413001256169485113129232490242926409267586696176488193198567751205876713275361572562573805085804482748114874177739723383383930632364929109171782564376928314576135714840948203954735021190121637439436941393430267626947765869607688864315866957621989636299171031520167158306213896444191193992243955200485634163367788394233905558423869212499450231690352755768921685008009146732980206742099723229555503214045644994472254820610875874290415084629132409203589559825515753102983128872378851266331819918100842827519065633965499617175487644696787014556801886798727713864718881953901732947221213145040525268939943570127394943034684460312277175417728895995044144289303244090716051719034268388538435050397812279273704841712658063688481302031459676866760939019932630126856008898832839138868640218233416076477627072416771007802789054344686311721740772461250878604669327908063306644395182775240221330755712829576330382923325259696496590328969907568976461178376280491796240835413463995719663559692275126249087313456093630486141580122208685675675238514502095947204328148069208202926389464848939221186767049045107978660376563890333834573073324471051137559794831093863347352594450013180103823530961742862976593627474936177431212830906725098526252431074614706239417755828756237028759634687687262692107191235565770324068559471277837861335520309774958044434905769676313151955067573140290863198986768241572632535129656132294820228892986372737485581948926262202730644474555751528235737880667959110887152312454410452884262028078612907706262922443176777156384105888509250621921548567337938337082891302126291616459192043300326831034973867778276490759408652786064818430751410140010852455446054753718829410632056137425015469795344325309451202243275892845176815141195979035153598777037042494072324846459233774458144571352740818527262024525883231314571514120564794157185307915176476310522758674271010538677259162513958798653582980447362701380585234648270656294180370432088743417879769627156220587652257770818082314389479343150782866318331868476560642090985508689011596431633938211212262160746701667169708180524058616779360004107260599593803907694073480770151593122332240084901029531022647449178382782610371346369984779175000707057421208671004761511398317009857286801316637626077976430664580486392922090345177088827386055577594156182290471509040313522472663855817028616932599280329973100168147833188899219114286421058993251288404606453631997954237615934904133076736217088962441773638474702171667512394596013416669983130228365598076174736255374968234001585460800904858474227789582741623616024466856693511612051225894119436933242712984155622643991231298435069476354946496054309382547704676127000)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [60127369418428579171563122113338489861937423019283601726453579467389052540289000200552571072202790992152319080478,7339766774710519918403701429665622531951158291986692382120282143393344146911550506566565545549622863561078831,1039013190695334286051438150490987001232734842381487243356553885757230881132195445517941061902,17201464199093058415306137727842575,30507051718886294101098084388616464,4697656369089957577769750963609005843219450452257119451692140986846797965943816132634136062769184412985833745,74556815046991010690598234679248092421033151261625856809333014438687120607722378645263125372797399208449640872211,60127369418428579171563121614497558205105355192384669288999539614692223738904522981904080410738577519930253621524,80118163882999447607358363544406874370393901010256955322636158426712598169049183019859130733598402366992919148821,4679299418448537592401426729009692554617901896347893069063779621444526677312618397119119918436805064003795222,30505982130226771147789420436633895,571203542291081249073654050664486329597790964210116869019554641402408199503573859396817357460418322348542,2700650360008501624294525202941184363117055]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 101181622750435408905497377216009541344434043869653514902325192308287476510498318668918418803826215703521939221024765117455338789018928344921563013143017508423348230324370914905966813230495839219053259272397528385449190100483676140384508458806179898612434969140958083462828358615283906507859989245194110021395910552029553407884001726618797972269296776988026105158973680970889489300746730320890070576736444509182050816618127505924634041047858416602769894352563131375374229051325486179305774479079389548067649925697834954431966798737309241542985867296151913875307249647195971975779801803024319081975124452158923715019440153841115932068399738819769809407298187165744258377547636494847894233329670487383921041058845665392467091591023375118914749763194887139406402101818070835947030187017240301599592241853825738006392713388093669998025307651434110039914427146888881974596505170924297174929477408033440383760324391656748228543994579277268977686743320514687862698171457733408717304232830214203026483659892376427409063307369072108866651835546152161204627415438092675526444555074712830600052941443505363592350771388707890619958754795428218756045382568529106351637753520341174769587501443573941168648952017391661638028995662553049438314547725638984777686346263790913210950976795126269767470414875814265723423325336622269421485347656416154759780422310481738135182914927061913293069286206591906361381854225720540572254639291595228059318552651199402706261972395745617569110212122541867214486209077370904547299058061255682903030168271545285170871134270548450391753470993125984003013270464419001736855251264642058160533728849299476189554785040506297044491924688977198632460883964595363451872368936129412496714637082537520374414408563445069616386525362730881439752429099957012564390771436200792839484563668221327009375404278760623942550540256652982414931126566861806097746349083472617479485942639751997620883074202109979548326298948137701015489685471761512289080219669984428128909426594952935527639947674138003311361739727855748129275598819552405281290775290217189155479668749550211207884658325459933703118658171147365226126985214087531306599547553071993313326303464326338310050919996782664761801400474788487090578679975655410967177237477436172107692333231621066948017252877311826324723642317527840105213104607607320224682852099923954232785197982183132406716831848883997453639837121443967958827626252676810488688946239036352467748857791515164103604530689900086768972793738085036598382886133024139329040649386789854215295903765723046124148781017750344806316865419058700729334516092894595009161562681017557770912775107254916964150668867570657733044937636668024145777446964295648501209376630465335255469119704143215832999114029039339142681282928450835331169719761647954755134529980015358652723584234254473800846708)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1110983119115099467690528793625928821564959131139302209786974556938812155938779635339212832038192379181568,30505982130226771129706851936811525,69726994908579254037311285481504678905980342310805281862738603686816757891162129342601183270042450488,38332820835930419956952487764047401407429852334881940021770482659969822594805704072928406564364378240004420385337,38332820835930419956952487764047401407429852334881940021770482659969822594805703910669129735151014848426410097210,4714342874379803979978128144955,38332820835930419956952487764047401407429852334881940021770482659969688768554447401996541485376048372033788164668,38332820835930419956952487764047401407429852334881940021770482659604402583982579902848106565925467799487030344254,79967857157701922280773436786212356800641857327126822850959970583459018102667402941574635488141827871154469190207,9706657346412273718386066468704687999436734164762747245573131340087824778472710965864349558304381469603248705,9633265390700591430014520200055021217331244085109362249613528497227443246437879452006108964604857447633500738,9780049302123956006757612737354354781542224244416132241532734182948206310507542479722590152003905491572996675,9486481479277226853271427662755687653120263925802592257694322811506680182368216424289627777205809403694004804,38332820835930419956952487764047401407429852334881940021721445799836462972529164280080987890188476829912742869574,2572472060214820866354010355819121150604618549881674568968923029180582173663770651339989709963527991140110020876555106887,2572472060214820866354010355819121150604618549881674568968923029180582173663681388468834151989078639233409118257587272264,80118163882999447607358363544406874370393901010256955322636158426711706095682440373061776148776703384620349110857,69726994908579254037163059845711179891495434885440663532149878226624478561237673647482857595932359242,38332820835930419956952487764047401407429852334881940021770482659969777993315306849422846663714469551703398136395,4679299418448537592401426729009692554617942339559304864880251581003128910721021819296179999011863415301978700,79516936981809346301018656511628804091385726277736425435735091937999460585253100611535069205190202596644173757006,4679299418448537592401426729009692554617901896347893069048808729154918630887631473836762054053179178243701327,79516936981809346301018656511628804091385726277736425435735091938000352658619843258332423790011901579017549101648,4679299418448537592401426729009692554617942339559304864880251581003128912714944942611968415049269794727639633,38332820835930419956952487764047401407429852334881940021770482659969777993315305632399027774104664657388797803090,44293322381006870950644679648551478789653718377156723366667419548658673602220604609186032257990663649950728645704409210272339,314022468287942000287354779763076312329665350327352852657942059406473829410746817303617642753115141704485667539630676,2572472060214820866354010355819121150604618549881674568968923029180582173663681388468834151998984576956465407961394690645,21073691117279812537172052834870240465753035160630678069087797019057996565484564432271022266992267183488302737777253127666262,2572472060214820866354010355819121150604618549881674568973861552064596415864495421705612925308305425945765398698224892503,38332820835930419956952487764047401407429852334881940021745962731315968383963664961344517523820318553353641638488,80118163882999447607358363544406874370393901010256955322636158426711706095682440373061776149809739067146593483353,69726994908579254037163059845711179891495434885440663532149878226625046468704157452319688501913303642,38332820835930419956952487764047401407429852334881940021770482659604447196364672784228001262579147624394596137563,38332820835930419956952487764047401407429852334881940021770482659604402583982579902848116238217630579239942208092,314022468287942000287354779763076312329665350327352852658343793947479631432619399448395786343048377465163312577755741,1191613929833500419270596456322258067140606899963718993230326485520681600817831450656817210022788744723038,38332820835930419956952487764047401407429852334881940021770482659604313359210421368380908204556904627684545509983,5366552050367644854878994617775069603686449303847319061780920027033230353811871941529769660955546660064818504387910548064,656327998529531474799479714155781114842266837076024978003035409855576308528517756265832549262855341811763514467007074,1414231471167538989502574238296121425497413906279901159412727795326885737916228346062993088865790470800356482264136406971180841548387,254550511615861076758227135240970467843139519978675724355448418565525262319080247402523046978592633940919853303429624161791752804,2928111832669213247939110607528287653165867639670187103458815586257930520586552910469119243096766029863211982730481451215160432769638,91052823015151047530476738585099811498339776124758756809720278381245280932871782746019093264277289575,5376638963953921841557337818364158892787849929326796619800867082216446771455746602976582565619673985353136826786422831721,571203542291081249073654161838463149968554029736082308060822622214034622096696141943678115444977060395627,464243218322108388639619430340694077200845376518515436498441812260525829193257321087469261426133638679965296301816430,16054316580033785157449373481793439103094100840479222071475592434251882634145255594665926562691698,38483200975584932543839394768234690271896760816456263723276750397857437384746189755155491032338371153968056351347,42269304273333688019813505215675045,35534340886376417390197104013955844347056442783859951815149579600108197804035116617295449215931289196089782530206357474359974,24487481507683044740558368620397815789009681213,13384332785132647569292361524603169809501597704609221552079909094683961080999826325311772162112318,16555627134337145824178807220789754669179520760904336680553542950982526151844286744872500308523940,109644487566905347044835540272533599641064642005692012967970298969195070801902018405883889481836248027,109644487566905347044835540275625757249016664733585067056333379547164597777821305693218567097610779630,38332820835930419956952487764047401407429852334881940021770482655950380767364772268819840772351336587743438420976,25078686748001608064292762025025425464297662414120027405784783159018939571122256356240888373394068832674643517326708881937785785570933759]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 20409201712527188304008611900009625889329350110536814443267819545109683922085462766282561045851477945101281223334717001907668511110387551137658288355892762207699102437530184783764324923804210670817866850727350338047231172439977599932673158252902194336801508064070598986868195651282431115854249348408200799827171943115779589454561808578514236711818380852358803129463865705180365359996673858678238812429274481006640531285408802061613328495106066147382785132436298216292258061422612043675883387969195832485450097749814053511689615020154245639016543180674914138348177936665405098419748404233111211410072597898582610965861342422484248433141420981185660414316250255421690404883984075524099345404556324480469453909723024166234655209600573975244796911398020286117218789137611776540230440317875398820563758611926368022689324175715834292456626604280095270281351783269524989489544114708235842306256487240334582269490521712595212131726289074970820086186483782453156625398110919392781574744334983535989461701764643887211819894738383972777823732341992979249402828670306196094500657225717674692938917215239240648454517076225002165122236748039499094849242176749142767337831828104755181409448045120591969754460877597585296067562199561867354631659269180229262848956402991832865213911257958086979683327281280618773480348145699836042065029114323477664422325194726850365501091669836824706719897058721641853797426822058343865137495700005932780376006118410272222441940479568055968603752688320247382616681575344666767268763513947098565664831292114197577506250345804481566460829023957196481019149348384366153325887748430545345044901846865789504201341854427739060912544471868486808829897350643255277761665193738718283059843095743208526870596857215442266363515962792992700865305158977921502476929240580633686653717668334751039375453008064076568627211164112437218188860778623972619030469809276007304770626433448185671666603170168592537056421945512337860071593834382092842671896473828167734359442825812929801121281956804364962154375531268754526775775212401573626726320762680832687446148418640660552671140280729326717740894589172284833871492638053392024251875009640487132456026159144882553904815529803306107868781957036152237389419569524211401975048854319588655332277898450062261879389135277359941580552196439201517047122618010788228145870695708968465807824415792465765997369509167842820642511013198860670055524402138690076697029220759286465711720217230298114214155001997673577183872535236828644008884687833857381041474016893908196601959813917919196102378313533660822460570165041185007533466178192513656570184688931677710502814653177029949674885374766402266754175834237710706394778294831044268037528570982204019265803246954825123312899000130615497133269956445077795242819283500643616570382725001118237976980124700146910987821485534378747094411764227349657916035111222387043120250140964512043990285734146707336178724915592590479859058992786316750079284082261414745698095367818215277594943748749571608581216317841651898705933088219946834565584356842811378643036329253)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [285799435537612702230394084892914170924,1633829685685137642735883705550426141974951569547520019402195938463954350740708084306403245101,38332820835930419956952487764047401407429852334881940021770482655949622525690480688012088566700160048014794275886,4679299418448537592401426729009692554617901896347893069063779621087649408623241642507450830504105733819317297,314022468287942000287354779763076312329665350327352852658343793950472786785873088624876932880451325089418662157335604,2572472060214820866354010355819121150604618549881674568983734378369637607768533587451754497253816244689466531948376734777,4679299418448537592422316308464431576821243252824695923324069117363802359413269143159604784887332973672774769,74648442579278458097682989975667225233786377501867343971826285601091761386440641948591124999198326012,106067228877151385419309278831504256482633162117932760737070333,38332820835930419956952487764047401407429852334881940021770482659604447185472976964094389637362013076418564570366,330042799737249488999398656,74648442579278458097682971881717651258191005393059663536526998838489492612580747883524271667333414297,611520041609449128736219113166216592539948806604735051713862380473441385615787443145756925739411903200717,5009572180864607262607105275192714711546115947071068320327628552659251766860541755870070102483560948731854322,60127699691190995241233310383082220615529019368001705262984297705819365263876082966436176468890498216442053377535]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1172837734684963047695387609638920687404323364809804900864376905016199938076345265198661346949191125726753967358449318797116303953739869206023812851602919683099527580414689353441614006716873491556052875626753090394046806356375289454724797494681039965996884451514838450463503280077429604661296420740083478071546044243292483176233788610460565256975507700257345688764252559526476966810211478385461868476099386206386748305944491923464754480723176862712939071161561980965821267502154147896418425760438780381569032863506300829249134900969312560613284626169451210922232762283265955221355482928460103107212621226643288424517140353738143555748237368837243481325403886032116514876232256580179625701377039960422546500738171762574059428386676854470703793556874121617603882395194520131765912588764065699777138457483871662257522549986597171816109802175857249790502925452274310403389254782894002921629056308767330662179589540468435759188432844545042078074310734725363628191907240762415784244325740401237028100752440688955223304422214475790192443096511562164927695801265033756324378132597154946075135718428555856556076590589345326767856572730287597043508244688162741003609310779565062744881301478264097223955294249785530737966393029778819710153172259497356758133756465720831112220251220342427945103336727051088302221970128541208045742834348138544851085628628217706735092247916869661499085797635239194606604791619043721383005313402769702225843838084430381542517908019500724192851642095025197245379100212025092267906800064027835698585138834512154282056706396487030586068392556273800580304264256086549201499046748617118286356509606874677875044954675308889929576799673624632415420645668335434304359505452643216097172808670835684451143728714063162346991702579302086628464962771560275084465148496048544722238328968048901755789485553431099211394851083719545271521979528177140947466862693701046196125143965847300829649081443625111115239139121163024449523701646334205494755375429278331218050255399889535006269732882073151964016652093610125114111426112597298994687050897196688335958786631876906993840154539608940777738430685600159735106919397863106499333415627382179545453172972131167722793461169662334321018066325926418227625238382552207386804699600395956402497066098967480712190371159445974106203736751668034047096479569979693462244257808158056147404036358297280590671517171901341276622771833121655962889571839388140147841159807533205557932154012756417259298380743864623647404202703625900090114576094726948124283813575268434967773730516549769740253367378068837843183427642725866965486594563136563660001777739063270729596180297576760807943411293474123762866230294889777103060965333869449296271768777008358904150046782613766101012958817512162482955921986862002030003991634091295580679164329627106486325904183050247130711741638404176950951652092357498200682812)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [42593822826992114746585663704055305,64636571177354338969110908445807328267843867676188874482876316673244541391947968788347257753811297866701286260240,18724300374934922775279916673733716232079060795889140945354610896662300526191775890496665435553466,571203542291081249072439786256065985671130602581529915657199660777300952957611153820679518847640830852795,4679299418448537592401426729009692554617901896347893069063779621087594961450205520845435241121031326722539197,571203542291081249072439786256065985671130602581529915655371802476070517479498258546524193669530949631680,1807651720077649358974041761555749376540353,175401428183083482408301623105602656685133379583683,27436395176855531677370839293715817274029398961567552274881908738266209973914689385441699662964557518727367228233370814234325,7387815280415060154270841510026186832458262745965438868915103176965891,69726994908579254037407624498866635043376161297486017843241001656435197122379615900962561379960733473,4679299418448537592418834013751880926415475908578326935390492456250439675117774286461753195460272811902353269,571203542291081249074564676700479582342288082478048443631943127237367424174305009521670449303316018085750,38332820835930419957095088240655408549195578670040183944582242041273143136694109805495677762454155921747683164023,4679299418448537592418834013751880926415475911870139519055034035698149021278645877728486028224323935017222008,38332820835930419956952487764047401419190648992659397497867245985900548404740796578751179181563842409457889951609,4679299418448537592418834013751880926415475916806653191018652162163056568950697392676693625125063524794613626,571203542291081249074564676708621765796950995157568678451136196914455900947395203358260295532551902183291,74559915866081542599772305043097311989371155427694217814039479410283591421941663225256451367936345568635961589628,571203542291081249074503983130745636928623907899654884475998677367944030438085524843085879955314431868797,38483200975584932143333668932842418579998293369501411470058566751557716162246690972431809295636989772044620119934,4679299418448537592418834013751880926415475916806653191018652162163056568950697392676693625125063523184000895,314022468287942000288522962867449106835010180796253003291236749413906509110018987323223942273831400265043991871995776,38332820835930419956952487764047401419190648992659397497867245985900548513634477225819076107393891521918650138497,571203542291081249072439786256065985846380129347136579422164648555743291905632708001172028712156588523394,2384668572621533549007985013471047783429465608259010431470283455369296991678359803131639359598183228978271173716580698081303457808259,571203542291081249074503983130745636928623907899654884475998677367944030438085524843085879955314431868804,172635677632756224305155739476570463690045830935711318055010609765857125963521583088851277446962989940787908768292999104672415621,571203542291081249072439786256065985846380129347136579422164648555743291905632708001172028727552435666822,74556815046991010690598234680097898898260927184460979409952315437363745577640829234244284583808573614865936138119,4679299418448537592401426729009692554617901896347893069048806902188538299425797970800149225764070414337818505,4679299418448537592418834013751880926415475916805849771054339637693321845978703831298277283566449909106327434,4679299418448537592401426729009692556053546019611742858626372800879424288425175412426886259648970514560565131,38332820835930419956952487764047401419190648992659397497867245985900548404740796578751179182596932139578783022988,4679299418448537592418834013751880926415475908578126068134960082465996929856231641136437920086049962797940621,4679299418448537592418835531461961119949767230613036346930596164501497355024047881876713552712194534783696782,4679299418448537592418336690530304287881940331680598892890743467672695970546829233386052088498722312718237583,571203542291081249074564698944321402150326648192786159997857355190943428399120742506175597220666586283920,523346227616700107458038096427224966025798090541132552419207115866954859835184712474865472708472849675560135323402129,172635677632759918544162022343397157211193216347880342894939847683728446436565324731753692870709169436051078200486425679062220690,4679299418448871348549796999000301934096368114270872882337376653417774807368493270829481306368136075125309391,571203542291081249074443259902857657730018531198799274907956459799958280820428201441283131851777784266726,38332820835930419957086948551245148861296570939142091481088082576557068445207150875542076986392577739868703145983]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 53199291421694002165988113452772385670206524295151263707341242672320866751423874493919469818440621102650185870917106755901395915938298375980862588741279166080176129604522351757689878853676845607006975657866104595300138395497655876495434273590735090366456334234129520125142292009822048695891283422823020515655130990141185607610188546409673880822116376973617743811674354387592775838339449713023138594527465868907293671337044972990677746784100941299554853040872003456860776432084558999544524995267712699836490646320565271897587859602012498963873338431589232493527784234222701013725822581224975642605425297292014452986719411984715356191256622559831863366785824170612804667042508543016363295816273373271541245784421406106687272876630807676875482732861621859852314630562016299801767893511676395598696072593829925374870606227109603321531344672595112633873311010425837056773299202155581175416132441634929632483025713288370662523323317597526726226667610208849505059846380885021589533719687040693193770638508800560643816123136806459234104270906320814606853899326283551785536422323709351336179456695356249046341503693064734508743808830456525342995901643117438336352727490623485709926235009490256921545956463684975767995108020003943910500589967497589230262365356775274834973882423302826484113926085263207463923083715778100079848110425323867868252869578726262636451693678307157967995870354617920469068565610892699487770127954853701322712194279449480522904632630133864852349884489403433925110743538086628453423967219444487721731072923911801234113249088471591164745314193564416526784919383885059270412407328809442917909813298942177817593917556928387129578447988014511184172588498069220411268001062959476413388865458841544108274594928832067248505735707722911681025154685284577750162548040531801071001675385038174048588705888580343875275796453268275252068406333066017187771484874718393312383688141515407367704212130314031724427265043910563440800630212657685450565112935091621613430494860085461245908765646961905697609121263624696720454035578336574495030856224128542546486079714674118185577501506859875327033810412456856180810539304054628879251635225067388835931597455605039258181469271318288940066380245620034439764423818815385064900389440689368817987975038073378258271332237795518370508840650082481306262185764719375908569255950932328177143704936572918532774024661679210587107256762243524933838871680938243663394407896891206671037498630278608964949072902690215163175323365414529840332200135066070537162361817011720548631198559341809671714253654758777327417244427360456461410026631177344512357776338640147159401702161260335150295149534903663200127451730748779596868148929815949479069725484939661091801917192631243954823190829097061563717055418457984182071312530400435231580748688627494102333483347371498176514937239264295075377011177378954516580808084251490897734808639134789179875220916278287170425999168128447729214236152306532880266677581009531980940531505263300576873926631083832341313901847649981)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [74556833403941651943681071455681089905114630164693463464123767007651664167451920863441617736225729051287460364293,2991152096371856379651057467519,8511596058176178471363235412459306035568379064634523662505005085014062134219689813478222740963457,5295943655263705948130590344239064771715046623300883385024908977324542545396955562591873579695981843999998899226113327236,314022468287968877772809279649400544121303403171580074772566148453986414365797389676723113385596409893607476740341893,4679299418448537592401426729009692554617901896347893069063779621578331148505181419064053051240981122429075591,3683345481733993382448591465042318275885172318695505692077770949914769093676810376,247185130998701046301199420803050166316048159424197940909211200989867103284438334526505099,3683345481733993382448591465042318275885161428994663406699027790355848755268534412,34401353679209041055179220847968397,38944762048523317050809772762218638,571203542291081249074443259894715474275358906113503212891528380393912337380112638047176548023999018418322,36997502142332281569483576286920871,249905249039367586058801637076544176296,4922357909327879616542669652141,38620193936155560154156672540393646,16588313339014012692884891875123419126962860041268263153863351539630162481855790400633184511443277,16588313339014012692884895850704562759789984071441701449918987333901187545289745271952416585138558,1113222863857277274387823960724894498200717275693953488270849224823269433912680764467343423141157240160653,135891462873202791980113034241011049488082561746772623954414914899445976566387125354176685388064735735,9119521700718815411413696319522179653475242770212824641229047615302253478464914381242362991011367435645338111]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2873715964866770492408803939882042091689641580432155909531193268391644822216111086573290610531246099324272561914792700146443240744613194011590290417000733505490385933692077216941273394564054908873528652378546922122159796034200831838388965636552105256595828300677349077882470113116602424192012362166239626963377853023051072039609365596599067457465803686329775769097723622740156050368207603087738014889000656119726540144650168439673224289659313270636428335378084720372999006012157425154259420681293121504579694382379112426783753040913269011007246794982397537695927446915885478879769502096735488723987231059361178637525999230682540513954521731364869541250128909970648014405927203183077829754274507357156228753853389452825756117055839897973525079501789590149222176015976210104047198419242584688501196104819118844088232229791064144235894536083960216837156137873119836655353178079132218568689359437251619864871729396199145247416468115570199464121222117668755504908890006106334923584801947571979526431521790239280271210938066438480588252727567103044068312050781566053481107263757959667952720876076775377371102992410965437498498328735193725351901567405184412984334106586166590643998114628510851665489933779792435048023002318243291197086504428028991272897311442447594086939086471653295246634863631637819563188030762656284504128935602502122863079981797968512479633101828899863963199840027396774359162788718431268981807754755231097597658180414599816767013474904515347381114509143578217572198689241228535308264495921040106153475918526020227738415691796467656576022307868563541129339531020364435970635446096891963948997594829830967674596344879635414231816932311474132688367032565918399990675256837306194804743935280462212893773784144189964788609143849257412659449279347056336583386368839899940575674504179386225752647169563729109364038960745540843485236058936674746048759992981200775735748841852801825120339860802116195868324010706870072031172598273583859927803730981938386778776841663901167524878049326541390725429560592732856941869471727735769428232621779478787896697033026779180100054570192221689494538707515461826434177153800218026432035030026376797926454625757944368822455734992003488625015505146425470979359881347905268538960281192697333386352382598390349086361509945987616798310416971892145433148773928156806683535219500861562235392635076985632275909034907232330545601040512322081002259082874554095581967043325726485429377728955202242974915624326990407858892871869030811200144000510968546560119626510412598497758586706121237008442582842321353188023693817292398024086496181911359549237294177759678489198676548967496589490472464523853946112286313050462890478501378318503475940227884854507686423119623344383213856339765687100001838824334050211735757660544542208034068497581546342798760933853833539304353759409800819864740994173094361342695615765594173187901966903860068248)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2024940593141358971299425277725026748896833501131379779524334904739995560295268731893615543237,4679299418448537592401426729009692554617901896347893069063779621533729658106740889685262791527398507343365064,69726994908579254037422463980459616622964510916040476579962860771387833419806430297595375475249759179,140914395382511031741242093691549926348,1414231471167538989507835817776382103972726381359457042228121022708098683135823214040081273913392373350786208181656733840264117994445,591068576146892773116262132613279925596944147550988290989517250063893813396595203453391443278259917815766362172015566,72151925799181246718293717360019522167595721136595250364931304939439984351287773834286061636897472516764461810645,15577653234929713199536579652273114,94907467463102295261225682207718004442073760035133844346584689109581355739451718931423558459264244051399091352235186200145150110837621507035,3149775534528440353936776586816609154702277035596305790673971467062860241997710301,30506011845625926032568558944961502,7798466497908534220725865851537415748690251779102462149392505005826620059257910139992745796432528377051726837,951961242420475368740950132309576712836271849609454367549124360059989883869682724347646756392726316565496,114582583300165144824182442101655636213087055364438419732827335601400353987197057674449590952254580518761318010031155323739084980817724686648055480501247]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 13665685878328373162684622121996962586809819678778391158858479595340503762823720179198044383473470384635642161608018416370310062700727717039227449817430154578196690220191230217068398458590023508900438771385585760774885613249679431382002400047966454562221262158494415750218580855606679421595865979215220075839477256220097132949701165310349662886626219340711684507619246328193868158272596895903023495830798650977637844081819473173925263430491475670168983223758773894031556576272728575274863832887132258113379713728786344891352180788443720582698378058083026370167290985123484318059891856233405865320957305421418388951311432162326774750563113028928081191377454256775204639634014258854066108616452380740119401615302165853640568806437913821926726633510587538245231488790551382100441713862735035717522809008666709323885516847305615743390091826557153402846162581897800267631778255308441161591655589244147534810389297155872233126259486450498556072780914471125759029724310905684681813286316638916419514005039529188090466515718627762568709603348462671321673467169472719216857765566157850875696788986609049799963478419306515385003040798614154734344470069610476732435986038602322917682621283542826616585398949364293889595205330230672324412935093625779313345147707825194099280192745214146144603456580857754498012926362928993346351348159489998920364649241041209787339394529827784410316687956827637616851621988703186228072371581807448390850071343614484888628906084127147080874810529693383889035134070441865152951934345883891471463050840176628070441839163058602681337654997557432130153412256164600313279429458165566726024819338027863340556278535491000301678488630218752183253216624981703446009997351716111006039926212157401154859300277567554183906395405849049803435975480219024221989099120821213408922269359235522778185123026689537882670254292302556659884285569974707598611671967977623707623011290208997677110101264342563839119856596706343036296699635255786420215608983812117611238367919072705745377234890983127283768899800871135781399707928856546280556683024572614832031207708228646215618236173773868034140887281813457183796015918853426082126464782648404171393861778486027383773700103642204276732821175287563230787516755540505862662580454791641599927201685581604633835823038511252620171997397610564495599103359338145301530099871709100052284260443800438632090117439168808436408989024090551180291739089010642406379160563776216643130768498842441730826524235696672884066973355395861772721020171806866327029177634047525346527346953957331222506110247377398943466580984960268424086524863045577774446850267365616904001231014249673661981844120480834531493690426904920788475598184882325698985236193458008997292524463878672545200863204910142214468647572411710287595124984757416426823296015548191511181477950747238182142973841180)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [14185327923602988850190492455804000986162898641781756381987865651915148094798787734600424108442701,2572472060215004350736997777682590912136889390485835509121572961902498487938626891331319456516242440988595734377863955585,38332820835930419957111399946761385953478877484673791960127026751851859326789674096876351694829400954631480263897,573444380992426462627723346449461815767126363046023489644586066783427397991791907191574761540396532221146,4697656369089957573698165748776046850021975484962921227227197827439878438704283112905242050180048695108682971,4697656369089957581848298947059630341664379767593021154793473226706812832118606766230339887221445653344404700,4679299418448904760017363253718767830178987074020752249248156503137574674940282598248034506690020805561140445,4697656369089957581848299250616481517993775402830365875070860908150861754472447359410490970138629148214674654,4697656369089957573698165748776040517310636246706074899721293638724828578978717336859717354385145377530692831,571203542291117919204555197372795270610387146281485812615884375460388475066225977844053410511289044813024,573444380992426461632773316777803711210358012453154749479084365933540259267902877930910386466485675607265,7780118508980613648632978616597392357488595148511838307234809965148128703532795944790363210247859590217712866,573444380992426461633076873629884887334290761334702043892578482919293068925326647441154641702539615126755,69726994908579254037311287291308212946789141250393663909388022993233163242351780365149350260763641060,69726994908581740775147300470868660487292459428400362969611632694049972751604101555162565452501206245,69726994908583730068092952282307470289292570185436206213251175943563525155503092193706466839082681574,8511596058176482028216224747974534873995675470924216558304956098119345421507096283328118844933351,573444380992426461633076873629884666303159782574621675187146184262566284863696374988551566025042367202536,573444380992426462627419789591949241459451300214054430961625097465486707896497804433031971755696364569833,573444380992426462627541221240811788634853567442236541694471435833973625943375845516609703287885995820266,69726994908581740775147314040254117985284110628125168675225834249126300756357699929098191379821085931,4697656369089957581848298947059624009284499601863583928255230564086852106416320364011993979384820220595127532,7890206442548137081190297533904669474214562538126439095294487568836991238550162902625832362886226209964934381,69726994908583730068092923333953701887716305191722292515179123492044079371534903541352186975971558638,69726994908583730068092953186822739514276697911485570499829023639996062612265272567086241513323218161,4679299418448704474562615617184301247260351915273434220070837045302284402698804932623579082475905820192261362,69726994908581740775147284187385080358723717908361890690575934101174317515627330903364136842469426419,69726994908579254037370572840997840166834137332609316028884515098426250080014137800326916298005136628,573444380992426459643480371138660234746440263500487330641130768643464393229009665691682421703926521906421,69726994908579254037370589124481298967414751114756584397244595818257626447116753299959830393171068150,4679299418448704474562614767377824019484429080150833600769838368677314484248215951464368071301499403896997111,4697656369089957557399391200375308100963332147757488391522407333220874213790434129956731499631342241716487416,314022468287942000287354779763076312329665350327352852657942059406480040837345076328277234955955865876364811938415865,314022468287942000288256025599038283109293391025803190376175916909530184879530524654635035581352675656585745721836802,307606752967838851392222751110707227223207239208145309048299664247573731984666,19535204946915602722502585022391085015593223427069766921882745349058182257585007768055876667432407571614133371016147922149971581135340922,69726994908579254037363160336599505624333510039242681686625345981658571499703933218843140263013107069,8511596058176178471364140038156472568345125712954904036785112746156972212580607102886034511349118,314022468287942000288256033747182188447237734663941820749838771552810579751544203540228982812011606462386922164700570,38483200975584932143333664954256482837542888997024382639750199390917987773411398609141855327444918169710018807217,4679299418448537592418336629807068257719287068325321781943585873437045500853896889580662661287292079024752050,21073691117279812537172052834870240465753035160630678069033873834513222950457906175040891472000868933153820021459836861531572,16227165769254961953471058037622197,314022468287942000288256033747182188447237734663941820749838771537836764503170426908254422801722253794692883221169593,21073691117279812537172052834870240465753035160630678069033873834513173844751180695016262122310776308858462723251368139802043,3723874771756197647669024048578,69726994908579254037363160337593424503078751132688130139253301047186182795583090640923810506148529653,21806869866035462771189438844786494612893874556567535929536830229325704989649430146046994804279877375038615191196289651066260117897987583]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 63253115957209568997858562539257559611102723951832119594275782448272491597011478344216018609497047944327277667798435709144468108923113131192554349884078118847883061723789299873145804664631294714848139853960286670196141298729757585453280405304371284548213031198631843250020307439551408819382965804224542351278168775605882508590692572064039954483134996906603401995021118178029774254774929026468855584270536816634839544071952690482082395651529064832175647841473808164380676270043333642299819413616865773983338932648491224561038516252457236349155231651025694849978196284034699937973221943268815145576462493379883384364797182793284979422771095659183396896321857618186161753529446211504337765466460000158807785770953955339485741222115757826855574032357934474318314232310748081978815681549150599364446199388900835085849817475182993744908225215079549237412102569394000642605942732126145587783533752014881834745344459460326543475338293348572562235660344093150102759099109434633782306401908073875798640097640577305732477759217127943765739183044022035614135952731746546454743703751502388117920147023123507454924058435460980316908088586741237771548909675194155656570349370954514528143399197615470428208447667589494074886178848762793614063181378047096852679083185324746773583039128483824704992599033528209100157526474488376665715754159776167098326749767761454537428196126286545945603667398034567790370325637867045805907555878305634059685766268919536581097621018480611937525883297072335186371707009299372034201541721732663690014078663000271456078908150679636165335824411210454157448498598802485634527688015289547487085598197978896827922249045431502497005954746340348568416541424524988029345445200307452824863179618825033258422730442556508010913916333569785437424919747313416681915277485544008617438779485333890996655964979949609461677806413260845726857164249928883787944954860606076239409675429280826874321908457052738285526456826834015972726653005989276389727893262619038615957500676868832359953096399307363765347848473518315184714579239530850808856759234857826302465371991964881923597861369367929686700391784661214948298252952988085694714601716581098711671804123617284977905333299453486561797175386605533970752965523303870580299527745292443251414103966796602729468608207499559221485211733046544334634505561880295621782872413334443618631929546368434827978884756416160663288250201032623815026719580724031010422711379347581396087687834100785906074630401557228506746640173710070488151613698196711459321003503766317673862858758672862242261457708302267200017372019171634249896880981738442714923675193343988387048216545568731954840665564394544571886101885728222052390542942644937661912571538951787523888235590406361461203233498430730884357607164800305251935121605752430172457954709553175487441442005777419949958273124192715183711442077400766223089165806715841895844910437926232217531556517435785815990935657187333221079694705625888507146172062522088723168797458099230095168677438566565941077)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [8511596058176178471357807658276306838907899174712241416824383054401681076764162142321066842900121,69726994908579254037163059845711179912888199383195383230244708074321082126347348905629539288832132762,4697656369089957581848298947059601393310611366016755817782598711716063321711823826573972906185172162424456859,324943303470900271920953023203803797389050351208376318429334146066349645995376686338075411684994824542286296082684863996166784680,172635677632756224305155739474656018551358201274516739346495758883822472882857272037271783329122638649319609454404336107930109612,315254382391991765758694278346659790896673467741436161905294517228158493371201233970227490511412758055969582403929774,4697656369089957573695679010791792655368609472663865519019662330817321720947876798614089748822501137703880376,8511596058176906987036398242798767483394715848594180154050314339695425106176000021417001256797899,571203542291081249072439786256065985846380129347136579422164648544851597708151295462266389117305970869965,2582563900555196531656207428032685980001203171616089598167405146370317899873192934417368608158944083943162075106951415538,39665930599475130757981281516099846835415721972592976027787784995633869918436578628327484448725924604615105006332993863796475,20988882395506816604472833832120542064658738069247836294150289203553510482835484915587594539698471771349801821477010474728939122602395393,571203542291081249074139732713454306646705253028735516908621947686307840655475816860278098313261424428805,464243218322108388639619393667580997542503108132505925496787602151429879443057209914238103237833670611647790437222151,13630809339459857418953168171157256,30831362340930524570515877785945865,21156363473348169987327653437093733826698503273714353420316832089257505914135695659366727071847696141182182250560986118473497,172635677632756224305155672276571685990499685372801381643492274555356006447146733119009298951535410571999168452930139876386522907,2613538739826554213955402848622236334573342,2297891169773721772634578994975,571203542291101620430006685470925452169397819288998795213581027928275329915378335746280408002060259280672,72302214167528130624942189527458685664845915825876126909486320706530864186762189562536370291661421541740574263073,4753998062509238272672796788515,656327998529531474799479714155781114842266837076024978003035532497124484566584962861900776521823800499478376598325030,21073691117280263494160403118090473292381984432293582524229271319419052154474498302395032805626542555739714574923483653981991,2572472060214820866354010355819121150604618549881674568973861552064602410944568624882921322265731070941628420586748364585,70000534789114557636848617997955766715200920210074678178353309103552496934658939592082911345257793322,4697656369089957528873426651088686614753234131663936803326293970523099767002451081228406517377959623419348779,4679299418448537592415352568942166427661677225720263879006585000639023451409166602427419664389480033867122478,1580432800146198529830725433074623290863464470886565680,314022468287964399650423445889430716714616889991875482140939940522954222847579384391387641519662768275018876683667265,8511596058176178471351475278396141109470672636469578796863657352115090681860286075166457323440093,315254382391991764118189411813824854224691925824352386754170380384174504149208482866988890628229555126219347861817315,94907467463102295261578763587949563263323128107452402335795900996690171645849672027870922333366789904902558615756714390080068899658113599482,1311030441289099107966295954854491387594760895881141029475674012286304176023565235502843316866941118513228333424630070398982327836728969218082815]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 71913645987888243809824448448880320571666533983497908406466396182132334200254835515707008542477223034150304256707886973513059629792927869067650317821383106714319009352421759810606949406346922351847716120354783345932438783595397999332144222469131227975837949388963703087758764517571697081496969824481934921236734113890414275086263619192953902035070330323266845473496890158433543484050765287148382486470923334388456643566065680615961412894387833799873483732328025365470750787359396689081432926482502698295821549932490404094322117112153775214780489582075505136450383237398670314024883741945707772300267198515446030694132061991087818465091639808207203902815653639497299003779524942518170648073671297647609307682222850984475706960654508841786427475343898189081521391124338489114166987433469281168628232919645511562002288245297074626328940370886467390004709610686669949176746950994992483554275165552955540384092172453319274913007757567320327206385486418931844072051920736195143667808770136823045124793072950295144278980252783179660297884580273817673490990995200163349656960583839340238285461841176731328631293740158071261727535228851815144006003661530430657988200040764021102911824512713537228742553492927113211963910260216938815407787389052596809920469341759139372466674807701392884041330327801905240615118573191499190740798652728468645691034407327092051810097799993419459149338832378616451381535028681038403784882763354401046123071791838343469460235768591800431703287976014757525875718619721990170959197940373365299955081316769587846336857037935814942275161613563809137850363781962789153657915699633954367843873569075283051661164323120411865363257938731122397504250336800081976322768678265238246995197033656162300836677398348504997879474789682978629953130197530875856753431748667482802160753377118062247651505127849644785499479423843623618423913775447626077548033258356744042897602936837050212617910042313217656788057359919183757718913526035612104127987336555250548992882911751513337171513096260394793695853262381037359200507194967868592033662896426049890397036128352038762104982302460837255439780708021435175674474579795005086640324874398189091930506640790626493239315063965654462158915988231113233429927080879262563692915880846324347042374321869637283225613302383519275993709515125549843289460879275170602270146949583589512677002076851462400581047134878832052111131631417308876558739001458907409585125529069582500153192849992568585116191197120595720039857059058427437863382997016006165311305559490265516854309276846298298225810207872241341923646385710922274793878120887410211869050282476036515538397460931437988749968043775562437896814368770097984477535549624648774500876652928430378018051863498451455489751985311442902879006370618586849888362973864444227290165444892794244826395460731824447769064704739163609005582098503287231422333904148951848982106963170516587389106737587147022235353774792198912268538248019761161773611810011817571235689287418271283840595515517528688169551859759753731516)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1039013190695334286051438150490987001232734842381487243356553885806748482703610656513906035004,1039013190695334286051438258339001795738603109775574014782659633901656075451295863639694756202,571203542291081249073593342262508901261491263802275282374102440468786174662233363842619811290859801004534,4679299418448871372995224393655785331604714965008924298361297505955196186288774814742959765978624039361563133,4697656369089957557399391200375308099748449542840887125763097056754325821853412807691743232612261256241465855]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 31404951914945336502365467130358036979515759315213910646886862333151513597259274411768536864865646313719598966954456411027304130087301677512834702164763498881126851075544031542322463777650149330282913856303355937027205134684865920434231295616876093808111057409451738814130804864840825664567715924544378157714154713996944360123704722922053405442309543372996352421614862607661082548606320526277351242092396991786465549190882813963610639328599147179087453410434190687715158978224521551842308693548230412916227857255454392900072557455577105539760511380407412070556264490119517374161132800171918058941178793624943742620825281752611999258793252717533909627292465043297984758684947741822625822069837893197654555105230924295736771717233706403320901460969571902838725035510218716807037046852376430485068500073686798635944263369755722842686637738433496039293583978512324104559344203782936703200533316664783120374489007433076006682371539372780642028499471939722793729992304158557471025207414342313920688442051291958384647824259250005264493513125745709518185680971682330635297010558018526693710310239338031647227694585285822892204265247266299720270768707522168112869247945137515733098822599469636044933218464510077160750476303950136104026580051047586702583165328279749702653477896069113403154525249373114568078100828027758352812444842119170556428875536048044154208106042016649860360829411610023778545418652037424638213746712966513634180807673657685136212792366028611877682792943504306097109876763881089018158318769420049968077229355349791249114525794682563713127411139348996454527638465001674175057724654134049665021385867220647034293857439140658399251788635552673463606879133457349732361805244321328723538018316288184980621970786165761665838635857872494192196686585830174929307942171275471000023835151186338898438126639226336517392540464020532638127093908697869221991525136552109001740499922175682958954204093095722581871451729918377245377363846369408838095368375130559766101105445376188438713834885555182750319766384323887019443188474872965201782065624128531814558014427120466132306700982448866811933678323019042881340898970003951653537289964643620443312411794439137898838359044437046089931352537537978145476390029885645858603060882333291131891559063436195731012791947401953161371559779608013118768462922089512217008264238605232040572710661812028334422897524920669523650351360717698773747045267541749497923709863321599620088932435388671451281532503077516288642901548396283218868530686817549266999939295362886754910833315147115242507556387604738167432478431074914100362749182863953793891017424599273771115792831052559897838338661987078702870173268666247490482105802592033102276231862295685837795231453790266666782462964376399309651653441865855519133338611956728775435774600615304635503970482848799526068)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [126832664879801548590263446104856811673917827439146392011298081740548330512045947318553282]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 195 s29 18944 (Replay.Compact.unpack 195 18944 1177664795950224375843947384027198128949522125519769385171073470619597924030722051579764451372696387183220768019168256325524333056799911766992199938366534259239385194866093565229153963279385335451895171290001441067479266005094153869418163932752000762691027911752201847900653398806063019680315456424465402210777664876812043721115909400427438091001004035985131723442517962075825130428253719256146538791836888302871750877063024337346705013359557933667437582804506881870218110728594474666690218385157681317757436126548160011893033945129419608767548251757134847188549478441252498772242388597107745320226882374942361334239429253294933413492911131652738299473903956317544930700642933679294640935506137542362850197037680102585818540329730555280475940389951087994563894724974101530365894785762398228236892366510505115990488938334154529887840387681850537820186068034661065452750506308005350480592619895787885633265581638939525359297478656622559002256580624694595958315380927180434828972180567236130058661148862871736706583776482726901987560438756664858151112338348779567054948)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61518081371053252258937662301671383326080756160415836009117207875059240402952 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))))))) 19138
  rw [show get s30 19138 = 61518081371053252258937662301671383326080756160415836009117207875059240402952 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61518081371053252258937662301671383326080756160415836009117207875059240402952)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b16 : f 16 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61518081371053252258937662301671383326080756160415836009117207875059240402952 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61518081371053252258937662301671383326080756160415836009117207875059240402952 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=33 ∨ z.val=45 ∨ z.val=53 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b16,b22,b26,b38,b49,b56,b60,b61,b62,b65,b76,b77,b80,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b16 : total t p u 16 = true := by
    have eq : total t p u 16 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b26 : total t p u 26 = true := by
    have eq : total t p u 26 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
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
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b16 b22 b26 b38 b49 b56 b60 b61 b62 b65 b76 b77 b80 b86 b112 b113 b120 b125 b127
