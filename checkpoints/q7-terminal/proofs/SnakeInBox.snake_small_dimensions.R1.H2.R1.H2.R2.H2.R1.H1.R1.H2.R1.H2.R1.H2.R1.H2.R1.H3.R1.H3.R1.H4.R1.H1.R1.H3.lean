import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72020360486915) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4309253))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374789) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 39035280089091) (leaf 40134925950983)) (.fork (leaf 40134925950981) (.fork (leaf 653673446876986924340606976004) (leaf 57729259741193)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 668530540958600917659877982214) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4309263) (leaf 683387635040142857783157604356))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 23, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)) (.fork (leaf 64327134912533) (.fork (leaf 4243733) (leaf 4342037)))) (.fork (.fork (leaf 4374805) (.fork (leaf 47832447049751) (leaf 47832446984199))) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 4325655) (leaf 85216110829595))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811))) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243741) (leaf 4325661)) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 34636831121435)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 34636696870935) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210975) (leaf 4292895)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 713101822022495500225963294736)))) (.fork (.fork (leaf 70925010083873) (leaf 4342049)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (leaf 31338833174537)) (.fork (leaf 57728185999399) (.fork (leaf 31338833158153) (leaf 57728185999397))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153))) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 32438747504683))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4358443) (leaf 4374827)))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95111044505637) (leaf 95111849844781))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))) (.fork (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4227373) (leaf 4243757))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 4374829) (.fork (leaf 34637770743847) (leaf 61027123585067)))) (.fork (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 96214716899367))) (.fork (leaf 96214717030447) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4374831)))) (.fork (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 62125695688749))) (.fork (leaf 35737416605737) (.fork (leaf 62125695672361) (leaf 62126769446957))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 31339772813363) (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305684533) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161703))) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 66528439902263) (leaf 4210999)))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 66524816023607))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279136297) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 66524279119913) (leaf 66524816023593)))) (.fork (.fork (leaf 70926620696633) (.fork (leaf 34638576050203) (leaf 67624193450011))) (.fork (leaf 67623924883483) (.fork (leaf 35738222026797) (leaf 33539064504365))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 33538661785629)))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 69823350956091))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 69823216705591) (leaf 69823216705583))) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 70927023349823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356260897) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734143692805))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)))) (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4342085) (.fork (leaf 47834058006599) (leaf 56630687899719))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47833655336967) (leaf 56630687948871)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070)))) (.fork (.fork (leaf 44535523123271) (.fork (leaf 48934106505287) (leaf 4211015))) (.fork (leaf 4391239) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 66527500640329) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 51132458688581))) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (leaf 52232104534087)) (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 827006209981051255051862458382))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4342095) (.fork (leaf 44535523156041) (leaf 53331750412365))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62127843434573) (leaf 53331750412361)) (.fork (leaf 62127843434569) (.fork (leaf 62128917192783) (leaf 53331750395977)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (leaf 63227757764691) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4391251) (.fork (leaf 48933972254741) (leaf 64327403610133)))) (.fork (.fork (leaf 117105840791621) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 58, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305946709) (leaf 4243797)) (.fork (leaf 4391253) (.fork (leaf 65426915254343) (leaf 52232641470535)))) (.fork (.fork (leaf 65426781003847) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 53332690018391) (.fork (leaf 4211031) (leaf 53332287348821)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (leaf 66526426882121) (.fork (leaf 53332287332425) (leaf 66526963769429))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526963769417)) (.fork (leaf 851768033450220264447797690392) (.fork (leaf 4342105) (leaf 52233044189211)))) (.fork (.fork (leaf 51133398278171) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 52232909840411))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 50033349713947) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 53332555817045) (leaf 53332555817037)))) (.fork (.fork (leaf 51133398294605) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725718556749))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725718491165) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 70927023611999) (.fork (leaf 53332690051161) (leaf 53332555800657)))) (.fork (.fork (leaf 53332555800609) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))) (.fork (leaf 124801482793059) (.fork (leaf 124801751228515) (leaf 124801751244899))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124802288115811) (leaf 124802288148579)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64328209031237) (leaf 55531981545509)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365607))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 66527500509225) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 58830516477995))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 69826572574827))) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 69826572574823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324303)))) (.fork (.fork (leaf 69826438291535) (leaf 69826438094895)) (.fork (leaf 70927023743087) (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555315) (leaf 67627952005219)))) (.fork (.fork (leaf 65428660183123) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 66528306159669) (.fork (leaf 64329148440629) (leaf 68727597867093))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 921101138278638931019851006004) (.fork (leaf 921101138278652443468940083252) (leaf 921101138278652443468940214324))) (.fork (leaf 921101138278652443468940214356) (.fork (leaf 4227445) (leaf 4243829))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 42, 26, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 26, 122] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358517) (leaf 69827109511283)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660084791) (.fork (leaf 69826975162455) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 66528440393817))) (.fork (leaf 70926621139001) (.fork (leaf 66528440164409) (leaf 70926621122617))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 44] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528306077785) (leaf 66528305946681)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4276601))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (leaf 137997098901619) (.fork (leaf 137997098901611) (leaf 69827243696219))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291)))) (.fork (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 70927023824959))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 69826438225983)))) (.fork (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023808625))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590897) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 109411004637315))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109411541508227) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 84122371432583)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 92919001391241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110511187435657) (leaf 88520954880137)) (.fork (leaf 114912455172233) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 114912857825423) (leaf 114908697059469)))) (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 99516339658901))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 119311307055253))) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 87421443301511))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)))) (.fork (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289)))) (.fork (.fork (leaf 136903761797273) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571545) (leaf 1015176725534081272640691126410)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547)))) (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 87421577519247))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105014032031895) (leaf 88521357598865)) (.fork (leaf 88521223381137) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))) (.fork (leaf 99517413531813) (.fork (leaf 99517413499013) (leaf 125906229502117))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100617059360903) (leaf 1044890913106860332580175134758)) (.fork (leaf 105015642808487) (.fork (leaf 4456871) (leaf 4555175)))) (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (leaf 130303738880045) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647)))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 106114751766673) (.fork (leaf 102816619602099) (leaf 133602945179827))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 105015642841239) (.fork (leaf 135801968418967) (leaf 135802505322647)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 106115288719541))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719513) (.fork (leaf 136901614297241) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537))) (.fork (leaf 106115557138605) (.fork (leaf 139101174472877) (leaf 139100905971885))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 141300197744829) (leaf 141300197744825)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 125908377215173) (leaf 117111478853765))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)) (.fork (leaf 1119166712108040133912984830020) (.fork (leaf 4473285) (leaf 4506053)))) (.fork (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912858284231) (leaf 4407751)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 136904835801289))) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 4407759) (leaf 114912858284177)) (.fork (leaf 1148880900271092483464258715728) (.fork (leaf 4506065) (leaf 1153833264669805403740172337234))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440531) (leaf 4522451)) (.fork (leaf 117112149942421) (.fork (leaf 121510330671253) (leaf 117111210025045)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522453) (leaf 4587989)) (.fork (leaf 118211661586583) (.fork (leaf 1163730740281207899548793618518) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 1168690358751333830316596461656) (leaf 4473305)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003407855771))) (.fork (leaf 139103053717661) (.fork (leaf 1183547452611514839355532492894) (leaf 4587999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 134705544192197) (.fork (leaf 128108608643271) (leaf 128108608643239))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805190037703) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 1208302022488926717672722595944) (leaf 4506089)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 139104127639725) (leaf 139104127590573))) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534459014884902752075886))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489711) (leaf 4530727)) (.fork (leaf 135805995344051) (.fork (leaf 133605898215603) (leaf 139104933028083)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028053) (leaf 139104933028021))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 141304224751861) (.fork (leaf 136905775538359) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 141303956283609) (leaf 136905641107641))) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229307))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067163867) (leaf 139105067163835)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))) (.fork (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067180253))) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4440573) (leaf 4465183))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751809)) (.fork (leaf 1267728283084202655529647472768) (.fork (leaf 1267728283084220669928156954752) (leaf 1267728283084220674327277469824)))) (.fork (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 1089541))) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))) (.fork (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))) (.fork (leaf 1957999) (.fork (leaf 1990771) (leaf 2007157))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 138000991215671)))) (.fork (.fork (leaf 138003004481621) (.fork (leaf 1204235) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214255627))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12214951990) (leaf 12886040640)) (.fork (leaf 13422362635) (.fork (leaf 13825064971) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 16644137080) (leaf 16912572540))))) :=
  ⟨⟨⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 41 0 (by decide)),⟨(jointC h 4 0 42 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1204259) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))) (.fork (.fork (leaf 1204291) (leaf 13422977096)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206))))) :=
  ⟨⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12215148598))) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13422362659))))) :=
  ⟨⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825064995) (leaf 14228414548)) (.fork (leaf 14362001443) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 16912769148))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166))))) :=
  ⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 16 0 42 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 59 0 (by decide)),⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 13087703092))))) :=
  ⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196)))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 13087719478) (leaf 109963377180726))))) :=
  ⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (leaf 138550679928886) (.fork (leaf 109964048269376) (leaf 113262583201856))) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576))))) :=
  ⟨⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16644595832) (.fork (leaf 16913031292) (leaf 113263120072776))))) :=
  ⟨⟨⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 131955220676686))) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 131955623329876))))) :=
  ⟨⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩,⟨(jointC h 35 0 55 0 (by decide)),⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩,⟨(jointC h 38 0 59 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 136353804124246) (leaf 138552827412566)))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (.fork (leaf 2433163) (leaf 2465803))))) :=
  ⟨⟨⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩,⟨(jointC h 59 0 61 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947)))) (.fork (.fork (leaf 2744331) (.fork (leaf 2891787) (leaf 3022859))) (.fork (leaf 3022987) (.fork (leaf 3088395) (leaf 3285003))))) :=
  ⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 38 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩,⟨(endpointC h 4 1 55 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285131) (leaf 3350539)) (.fork (leaf 3350667) (.fork (leaf 3530891) (leaf 3580043)))) (.fork (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743883))) (.fork (leaf 3842187) (.fork (leaf 4137099) (leaf 2433171))))) :=
  ⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 11 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩,⟨(endpointC h 4 1 41 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299)))) (.fork (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3580051))) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 2433059))))) :=
  ⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩,⟨(endpointC h 8 1 55 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 7 1 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩,⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3023011))))) :=
  ⟨⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3350563) (leaf 3350691)))) (.fork (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243))) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3842211))))) :=
  ⟨⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 0 11 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4137123) (leaf 19932758062)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 23690854446)))) (.fork (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 26912079918))) (.fork (leaf 27448950830) (.fork (leaf 29327999022) (leaf 30133305390))))) :=
  ⟨⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670176302) (leaf 33891401774)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 23690903604)))) (.fork (.fork (leaf 24764645428) (.fork (leaf 26912129076) (leaf 27448999988))) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30670225460))))) :=
  ⟨⟨⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891450932) (leaf 21543436342)) (.fork (leaf 22080307254) (.fork (leaf 23690919990) (leaf 24764661814)))) (.fork (.fork (leaf 26912145462) (leaf 28925411382)) (.fork (leaf 29328064566) (.fork (leaf 30133370934) (leaf 30670241846))))) :=
  ⟨⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 35 0 (by decide)),⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩,⟨(endpointC h 26 0 25 1 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31475548214) (leaf 33891467318)) (.fork (leaf 19932905536) (.fork (leaf 21543518272) (leaf 22080389184)))) (.fork (.fork (leaf 22348824640) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (leaf 26912227392) (.fork (leaf 28925493312) (leaf 30133452864))))) :=
  ⟨⟨⟨(endpointC h 26 0 41 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670323776) (leaf 33891549248)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363))) (.fork (leaf 2728003) (.fork (leaf 2744387) (leaf 2891843))))) :=
  ⟨⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩,⟨(endpointC h 32 0 37 0 (by decide)),⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3350723) (.fork (leaf 3530947) (leaf 3580099))) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3743939))))) :=
  ⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩,⟨(endpointC h 32 0 31 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3842243) (leaf 4137155)) (.fork (leaf 19932971080) (.fork (leaf 21543583816) (leaf 22080454728)))) (.fork (.fork (leaf 22348890184) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 25570115656) (leaf 26912292936))))) :=
  ⟨⟨⟨(endpointC h 32 1 41 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 35 0 19 0 (by decide)),⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 37 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449163848) (leaf 28925558856)) (.fork (leaf 29328212040) (.fork (leaf 30133518408) (leaf 33891614792)))) (.fork (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 22080503886))) (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 26912342094))))) :=
  ⟨⟨⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩,⟨(endpointC h 35 0 25 1 (by decide)),⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩,⟨(endpointC h 38 0 47 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449213006) (leaf 29328261198)) (.fork (leaf 30133567566) (.fork (leaf 33891663950) (leaf 21543682132)))) (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 26912391252) (.fork (leaf 28925657172) (leaf 29328310356))))) :=
  ⟨⟨⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 22 1 (by decide)),(endpointC h 41 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133616724) (leaf 33891713108)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 22349004886)))) (.fork (.fork (leaf 23691182166) (.fork (leaf 24764923990) (leaf 26912407638))) (.fork (leaf 30133633110) (.fork (leaf 19933298800) (leaf 20335951984))))) :=
  ⟨⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 47 0 (by decide)),⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22349217904)))) (.fork (.fork (leaf 22483435632) (leaf 22886088816)) (.fork (leaf 23020306544) (.fork (leaf 23691395184) (leaf 24094048368))))) :=
  ⟨⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 38 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩,⟨(endpointC h 55 0 42 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 50 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25302007920) (leaf 25704661104)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 27717927024)))) (.fork (.fork (leaf 28925886576) (.fork (leaf 29328539760) (leaf 29462757488))) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 31476023408))))) :=
  ⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 62 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 13 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 22 1 (by decide)),⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 26 1 (by decide))⟩⟩,⟨(endpointC h 55 0 31 1 (by decide)),⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31610241136) (leaf 33891942512)) (.fork (leaf 34160377968) (.fork (leaf 19933364344) (leaf 20738670712)))) (.fork (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 23691460728))) (.fork (leaf 24765202552) (.fork (leaf 26912686200) (leaf 27449557112))))) :=
  ⟨⟨⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩,⟨(endpointC h 55 0 61 1 (by decide)),⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 31 0 (by decide)),⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩⟩,⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925952120) (leaf 29328605304)) (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 34160443512)))) (.fork (.fork (leaf 19933397116) (.fork (leaf 20738703484) (leaf 21544009852))) (.fork (leaf 22349316220) (.fork (leaf 23691493500) (leaf 24765235324))))) :=
  ⟨⟨⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩,⟨(endpointC h 59 0 31 1 (by decide)),⟨(endpointC h 59 0 35 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 19 0 (by decide)),⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩,⟨(endpointC h 61 0 37 0 (by decide)),⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (leaf 33892040828)) (.fork (leaf 46843117578) (.fork (leaf 8176315) (leaf 8471527))))) :=
  ⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩,⟨(missingC h 4 (by decide)),⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 1 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47111585806) (leaf 71949181631)) (.fork (leaf 9077809) (.fork (leaf 47380054034) (leaf 76915843779)))) (.fork (.fork (leaf 9684091) (.fork (leaf 47648522262) (leaf 81882505927))) (.fork (leaf 10290373) (.fork (leaf 10585321) (leaf 48051224604))))) :=
  ⟨⟨⟨(missingC h 6 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 2 (by decide) (by decide)),⟨(missingC h 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 3 (by decide) (by decide)),⟨(missingC h 10 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide) (by decide)),(missingC h 13 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 89265382093) (leaf 11191603)) (.fork (leaf 48319692832) (.fork (leaf 94232044241) (leaf 48453926946)))) (.fork (.fork (leaf 96782492371) (.fork (leaf 48588161060) (leaf 99332940501))) (.fork (leaf 12420553) (.fork (leaf 12715501) (leaf 48990863402))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 5 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 5 (by decide) (by decide))⟩,⟨(missingC h 15 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide)),(missingC h 16 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide)),⟨(missingC h 17 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide)),(missingC h 20 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106715816667) (leaf 13321783)) (.fork (leaf 13616731) (.fork (leaf 13911679) (leaf 14206627)))) (.fork (.fork (leaf 14501575) (.fork (leaf 14796523) (leaf 15091471))) (.fork (leaf 50064736314) (.fork (leaf 126179762923) (leaf 50198970428))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide) (by decide))⟩⟩,⟨(missingC h 28 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide)),(missingC h 29 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128730211053) (leaf 16009087)) (.fork (leaf 16304035) (.fork (leaf 50601672770) (leaf 136113087219)))) (.fork (.fork (leaf 50735906884) (leaf 138663535349)) (.fork (leaf 17221651) (.fork (leaf 17516599) (leaf 17811547))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide) (by decide)),⟨(missingC h 32 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 12 (by decide))⟩⟩⟩,⟨⟨(missingC h 33 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 13 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18106495) (leaf 18401443)) (.fork (leaf 18696391) (.fork (leaf 18991339) (leaf 19286287)))) (.fork (.fork (leaf 19581235) (.fork (leaf 19876183) (leaf 52212482138))) (.fork (leaf 165376123659) (.fork (leaf 20482465) (leaf 20777413))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide) (by decide)),(missingC h 44 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21072361) (leaf 21367309)) (.fork (leaf 21662257) (.fork (leaf 21957205) (leaf 22252153)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 184840069915) (leaf 53420589164))) (.fork (leaf 187390518045) (.fork (leaf 23169769) (leaf 53689057392))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 52 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide)),(missingC h 53 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide)),(missingC h 55 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 192357180193) (leaf 53823291506)) (.fork (leaf 194907628323) (.fork (leaf 24087385) (leaf 24382333)))) (.fork (.fork (leaf 24677281) (.fork (leaf 24972229) (leaf 25267177))) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide)),(missingC h 56 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72020360486915) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4309253)))))) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 40134925950983)) (.fork (leaf 40134925950981) (.fork (leaf 653673446876986924340606976004) (leaf 57729259741193)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 668530540958600917659877982214) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854)))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4309263) (leaf 683387635040142857783157604356))))) (.fork (.fork (.fork (leaf 683387635040034771392100712452) (leaf 683387633859443150674689409028)) (.fork (leaf 64327134912533) (.fork (leaf 4243733) (leaf 4342037)))) (.fork (.fork (leaf 4374805) (.fork (leaf 47832447049751) (leaf 47832446984199))) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 4325655) (leaf 85216110829595)))))) (.fork (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811))) (.fork (leaf 18143888236565) (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4325661)) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 34636831121435)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 34636696870935) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4292895)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 713101822022495500225963294736)))) (.fork (.fork (leaf 70925010083873) (leaf 4342049)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542)) (.fork (leaf 31339772715047) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (leaf 31338833174537)) (.fork (leaf 57728185999399) (.fork (leaf 31338833158153) (leaf 57728185999397))))) (.fork (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153))) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 32438747504683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4358443) (leaf 4374827)))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95111044505637) (leaf 95111849844781))))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))) (.fork (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 4374829) (.fork (leaf 34637770743847) (leaf 61027123585067)))) (.fork (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 96214716899367))) (.fork (leaf 96214717030447) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4374831)))) (.fork (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 62125695688749))) (.fork (leaf 35737416605737) (.fork (leaf 62125695672361) (leaf 62126769446957))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 31339772813363) (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 66528305684533) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161703))) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)))))) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 66528439902263) (leaf 4210999)))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 66524279136297) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 66524279119913) (leaf 66524816023593)))) (.fork (.fork (leaf 70926620696633) (.fork (leaf 34638576050203) (leaf 67624193450011))) (.fork (leaf 67623924883483) (.fork (leaf 35738222026797) (leaf 33539064504365))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 33538661785629)))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 69823350956091))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 69823216705591) (leaf 69823216705583))) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 70927023349823)))))) (.fork (.fork (.fork (.fork (leaf 35738356260897) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734143692805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)))) (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4342085) (.fork (leaf 47834058006599) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 56630687948871)) (.fork (leaf 807196751205662006868798095366) (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070)))) (.fork (.fork (leaf 44535523123271) (.fork (leaf 48934106505287) (leaf 4211015))) (.fork (leaf 4391239) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))))) (.fork (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 66527500640329) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923))))) (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 51132458688581))) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 53332555735117) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (leaf 52232104534087)) (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 827006209981051255051862458382))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 62129856716879) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4342095) (.fork (leaf 44535523156041) (leaf 53331750412365)))))) (.fork (.fork (.fork (.fork (leaf 62127843434573) (leaf 53331750412361)) (.fork (leaf 62127843434569) (.fork (leaf 62128917192783) (leaf 53331750395977)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (leaf 63227757764691) (.fork (leaf 836910939368709853920291733522) (leaf 836910939368709852820780105746))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4391251) (.fork (leaf 48933972254741) (leaf 64327403610133)))) (.fork (.fork (leaf 117105840791621) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528305946709) (leaf 4243797)) (.fork (leaf 4391253) (.fork (leaf 65426915254343) (leaf 52232641470535)))) (.fork (.fork (leaf 65426781003847) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))))) (.fork (.fork (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)) (.fork (leaf 53332690018391) (.fork (leaf 4211031) (leaf 53332287348821)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (leaf 66526426882121) (.fork (leaf 53332287332425) (leaf 66526963769429)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526963769417)) (.fork (leaf 851768033450220264447797690392) (.fork (leaf 4342105) (leaf 52233044189211)))) (.fork (.fork (leaf 51133398278171) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 50033349713947) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 53332555817045) (leaf 53332555817037)))) (.fork (.fork (leaf 51133398294605) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725718556749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 70927023611999) (.fork (leaf 53332690051161) (leaf 53332555800657)))) (.fork (.fork (leaf 53332555800609) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4366867) (leaf 4391265))) (.fork (leaf 124801482793059) (.fork (leaf 124801751228515) (leaf 124801751244899))))) (.fork (.fork (.fork (leaf 124802288115811) (leaf 124802288148579)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 55531981545509)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))))) (.fork (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 66527500509225) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 58830516477995))))) (.fork (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 69826572574827))) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 69826572574823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324303)))) (.fork (.fork (leaf 69826438291535) (leaf 69826438094895)) (.fork (leaf 70927023743087) (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555315) (leaf 67627952005219)))) (.fork (.fork (leaf 65428660183123) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 66528306159669) (.fork (leaf 64329148440629) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 921101138278638931019851006004) (.fork (leaf 921101138278652443468940083252) (leaf 921101138278652443468940214324))) (.fork (leaf 921101138278652443468940214356) (.fork (leaf 4227445) (leaf 4243829))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358517) (leaf 69827109511283)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660084791) (.fork (leaf 69826975162455) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 66528440393817))) (.fork (leaf 70926621139001) (.fork (leaf 66528440164409) (leaf 70926621122617)))))) (.fork (.fork (.fork (.fork (leaf 66528306077785) (leaf 66528305946681)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (leaf 137997098901619) (.fork (leaf 137997098901611) (leaf 69827243696219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291)))) (.fork (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 70927023824959))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 69826438225983)))) (.fork (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023808625)))))) (.fork (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590897) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4505989) (leaf 4538757)) (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 84122371432583)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 92919001391241)))))) (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 88520954880137)) (.fork (leaf 114912455172233) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 114912857825423) (leaf 114908697059469)))) (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 119311307055253))) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 87421443301511)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)))) (.fork (.fork (leaf 101717107744919) (.fork (leaf 119311441272983) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 106115288539289)))) (.fork (.fork (leaf 136903761797273) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571545) (leaf 1015176725534081272640691126410)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547)))) (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 88521357598865)) (.fork (leaf 88521223381137) (.fork (leaf 106113677893777) (leaf 106113677861009)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))) (.fork (leaf 99517413531813) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 1044890913106860332580175134758)) (.fork (leaf 105015642808487) (.fork (leaf 4456871) (leaf 4555175)))) (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))) (.fork (leaf 130303738880045) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647)))) (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 106114751766673) (.fork (leaf 102816619602099) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))) (.fork (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 105015642841239) (.fork (leaf 135801968418967) (leaf 135802505322647)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719513) (.fork (leaf 136901614297241) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537))) (.fork (leaf 106115557138605) (.fork (leaf 139101174472877) (leaf 139100905971885)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 141300197744829) (leaf 141300197744825)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 125908377215173) (leaf 117111478853765)))))) (.fork (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 1119166711812874212685653246020)) (.fork (leaf 1119166712108040133912984830020) (.fork (leaf 4473285) (leaf 4506053)))) (.fork (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462))))) (.fork (.fork (.fork (leaf 114912858284231) (leaf 4407751)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 136904835801289))) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 4407759) (leaf 114912858284177)) (.fork (leaf 1148880900271092483464258715728) (.fork (leaf 4506065) (leaf 1153833264669805403740172337234))))) (.fork (.fork (.fork (leaf 4440531) (leaf 4522451)) (.fork (leaf 117112149942421) (.fork (leaf 121510330671253) (leaf 117111210025045)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))))) (.fork (.fork (.fork (.fork (leaf 4522453) (leaf 4587989)) (.fork (leaf 118211661586583) (.fork (leaf 1163730740281207899548793618518) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 1168690358751333830316596461656) (leaf 4473305)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003407855771))) (.fork (leaf 139103053717661) (.fork (leaf 1183547452611514839355532492894) (leaf 4587999))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 134705544192197) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 1208302022488926717672722595944) (leaf 4506089)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 139104127639725) (leaf 139104127590573))) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534459014884902752075886)))))) (.fork (.fork (.fork (.fork (leaf 4489711) (leaf 4530727)) (.fork (leaf 135805995344051) (.fork (leaf 133605898215603) (leaf 139104933028083)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 141304224751861) (.fork (leaf 136905775538359) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 141303956283609) (leaf 136905641107641))) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 139105067163867) (leaf 139105067163835)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))) (.fork (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067180253))) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4440573) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751809)) (.fork (leaf 1267728283084202655529647472768) (.fork (leaf 1267728283084220669928156954752) (leaf 1267728283084220674327277469824)))) (.fork (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 1089541))) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))) (.fork (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))))) (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))) (.fork (leaf 1957999) (.fork (leaf 1990771) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 138000991215671)))) (.fork (.fork (leaf 138003004481621) (.fork (leaf 1204235) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 12214951990) (leaf 12886040640)) (.fork (leaf 13422362635) (.fork (leaf 13825064971) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 16644137080) (leaf 16912572540))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176)))) (.fork (.fork (leaf 1204291) (leaf 13422977096)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12215148598))) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 14228414548)) (.fork (leaf 14362001443) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 16912769148))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 117659421818926)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 13087703092)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196)))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (leaf 138550679928886) (.fork (leaf 109964048269376) (leaf 113262583201856))) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576)))))) (.fork (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16644595832) (.fork (leaf 16913031292) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 131955220676686))) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 131955623329876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 136353804124246) (leaf 138552827412566)))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (.fork (leaf 2433163) (leaf 2465803))))) (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947)))) (.fork (.fork (leaf 2744331) (.fork (leaf 2891787) (leaf 3022859))) (.fork (leaf 3022987) (.fork (leaf 3088395) (leaf 3285003)))))) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3350539)) (.fork (leaf 3350667) (.fork (leaf 3530891) (leaf 3580043)))) (.fork (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743883))) (.fork (leaf 3842187) (.fork (leaf 4137099) (leaf 2433171))))) (.fork (.fork (.fork (leaf 2629779) (leaf 2891923)) (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299)))) (.fork (.fork (leaf 3285139) (.fork (leaf 3350675) (leaf 3580051))) (.fork (leaf 3596435) (.fork (leaf 3678355) (leaf 2433059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3023011))))) (.fork (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3350563) (leaf 3350691)))) (.fork (.fork (leaf 3530915) (.fork (leaf 3580067) (leaf 3678243))) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3842211)))))) (.fork (.fork (.fork (.fork (leaf 4137123) (leaf 19932758062)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 23690854446)))) (.fork (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 26912079918))) (.fork (leaf 27448950830) (.fork (leaf 29327999022) (leaf 30133305390))))) (.fork (.fork (.fork (leaf 30670176302) (leaf 33891401774)) (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 23690903604)))) (.fork (.fork (leaf 24764645428) (.fork (leaf 26912129076) (leaf 27448999988))) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 30670225460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33891450932) (leaf 21543436342)) (.fork (leaf 22080307254) (.fork (leaf 23690919990) (leaf 24764661814)))) (.fork (.fork (leaf 26912145462) (leaf 28925411382)) (.fork (leaf 29328064566) (.fork (leaf 30133370934) (leaf 30670241846))))) (.fork (.fork (.fork (leaf 31475548214) (leaf 33891467318)) (.fork (leaf 19932905536) (.fork (leaf 21543518272) (leaf 22080389184)))) (.fork (.fork (leaf 22348824640) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (leaf 26912227392) (.fork (leaf 28925493312) (leaf 30133452864)))))) (.fork (.fork (.fork (.fork (leaf 30670323776) (leaf 33891549248)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363))) (.fork (leaf 2728003) (.fork (leaf 2744387) (leaf 2891843))))) (.fork (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3350723) (.fork (leaf 3530947) (leaf 3580099))) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3743939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3842243) (leaf 4137155)) (.fork (leaf 19932971080) (.fork (leaf 21543583816) (leaf 22080454728)))) (.fork (.fork (leaf 22348890184) (leaf 23691067464)) (.fork (leaf 24764809288) (.fork (leaf 25570115656) (leaf 26912292936))))) (.fork (.fork (.fork (leaf 27449163848) (leaf 28925558856)) (.fork (leaf 29328212040) (.fork (leaf 30133518408) (leaf 33891614792)))) (.fork (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 22080503886))) (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 26912342094)))))) (.fork (.fork (.fork (.fork (leaf 27449213006) (leaf 29328261198)) (.fork (leaf 30133567566) (.fork (leaf 33891663950) (leaf 21543682132)))) (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 26912391252) (.fork (leaf 28925657172) (leaf 29328310356))))) (.fork (.fork (.fork (leaf 30133616724) (leaf 33891713108)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 22349004886)))) (.fork (.fork (leaf 23691182166) (.fork (leaf 24764923990) (leaf 26912407638))) (.fork (leaf 30133633110) (.fork (leaf 19933298800) (leaf 20335951984))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22349217904)))) (.fork (.fork (leaf 22483435632) (leaf 22886088816)) (.fork (leaf 23020306544) (.fork (leaf 23691395184) (leaf 24094048368))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25704661104)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 27717927024)))) (.fork (.fork (leaf 28925886576) (.fork (leaf 29328539760) (leaf 29462757488))) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 31476023408)))))) (.fork (.fork (.fork (.fork (leaf 31610241136) (leaf 33891942512)) (.fork (leaf 34160377968) (.fork (leaf 19933364344) (leaf 20738670712)))) (.fork (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 23691460728))) (.fork (leaf 24765202552) (.fork (leaf 26912686200) (leaf 27449557112))))) (.fork (.fork (.fork (leaf 28925952120) (leaf 29328605304)) (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 34160443512)))) (.fork (.fork (leaf 19933397116) (.fork (leaf 20738703484) (leaf 21544009852))) (.fork (leaf 22349316220) (.fork (leaf 23691493500) (leaf 24765235324)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (leaf 33892040828)) (.fork (leaf 46843117578) (.fork (leaf 8176315) (leaf 8471527))))) (.fork (.fork (.fork (leaf 47111585806) (leaf 71949181631)) (.fork (leaf 9077809) (.fork (leaf 47380054034) (leaf 76915843779)))) (.fork (.fork (leaf 9684091) (.fork (leaf 47648522262) (leaf 81882505927))) (.fork (leaf 10290373) (.fork (leaf 10585321) (leaf 48051224604)))))) (.fork (.fork (.fork (.fork (leaf 89265382093) (leaf 11191603)) (.fork (leaf 48319692832) (.fork (leaf 94232044241) (leaf 48453926946)))) (.fork (.fork (leaf 96782492371) (.fork (leaf 48588161060) (leaf 99332940501))) (.fork (leaf 12420553) (.fork (leaf 12715501) (leaf 48990863402))))) (.fork (.fork (.fork (leaf 106715816667) (leaf 13321783)) (.fork (leaf 13616731) (.fork (leaf 13911679) (leaf 14206627)))) (.fork (.fork (leaf 14501575) (.fork (leaf 14796523) (leaf 15091471))) (.fork (leaf 50064736314) (.fork (leaf 126179762923) (leaf 50198970428))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128730211053) (leaf 16009087)) (.fork (leaf 16304035) (.fork (leaf 50601672770) (leaf 136113087219)))) (.fork (.fork (leaf 50735906884) (leaf 138663535349)) (.fork (leaf 17221651) (.fork (leaf 17516599) (leaf 17811547))))) (.fork (.fork (.fork (leaf 18106495) (leaf 18401443)) (.fork (leaf 18696391) (.fork (leaf 18991339) (leaf 19286287)))) (.fork (.fork (leaf 19581235) (.fork (leaf 19876183) (leaf 52212482138))) (.fork (leaf 165376123659) (.fork (leaf 20482465) (leaf 20777413)))))) (.fork (.fork (.fork (.fork (leaf 21072361) (leaf 21367309)) (.fork (leaf 21662257) (.fork (leaf 21957205) (leaf 22252153)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 184840069915) (leaf 53420589164))) (.fork (leaf 187390518045) (.fork (leaf 23169769) (leaf 53689057392))))) (.fork (.fork (.fork (leaf 192357180193) (leaf 53823291506)) (.fork (leaf 194907628323) (.fork (leaf 24087385) (leaf 24382333)))) (.fork (.fork (leaf 24677281) (.fork (leaf 24972229) (leaf 25267177))) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348552,37192959747954937597962,244597423605445758851319034609527066635,244597423575720689470342858365197520913,244597423605448176702958263867608043547,244597423605448176703030374238472605724,249914984625695158228834904699001540638,15659842670925289361162544214577184,26611551472501694385986224773140514,4476666847251496850742612987940,769630769189,252573765106094788093570493781053444135,43567507215594198805125342282715181,42512821916204311943080085215842350,19180040270022906191279623248289334568771031098,32886730854116157514563312765433374896712696565822,244597423605445758850886686846007808065,25151990491887668129870123727786051,334986226631124635566015799560618381380,249914984625695158228618696732784169029,14929438218943998222206473618591816,244597423605431251298329449129104019529,1644360053834124851059899494347431228936267,13470597561010530488816491844017154292746227788,204715716399240931661029344854877540430,43567269502090665129625028923592784,1355818552886150667138461091890691679457367,17525824332698954829484502415052891,244597423595527730689204753130610757726,233962301535226727747133575536386150496,143572283387420077274761663656783253604,233962301555033768375663631139632320614,3169205089899514502266808701031,139864739944,334986226631124635566015735788138664041,140940972139,145237708908,110339657838,36602664120129122504819,337644439194149424428049649083057311862,252573765135816230549585931148931764343,271179793743935201530920368754601496696,24989711405599679413259709092335738,147387617403,233962301564954217193286210091148644476,42269670743487100654289191162679422,244597423605445758851427121000583958655,2951377208353343733151826251904,149531234433,129667010690,146314006659,139865002116,212692057483959033993285391561339703429,244597423456874818921487508091920978054,212692057414605377573633345066795798663,140938743944,3347527697054309484932488564873,129667797131,146311647372,146312695949,139864215694,142011240593,42918648374063510722972253082226835,3288099320137791868688260272276,3288099321908733349556975440021,3723878398533872701730916634776,3268289863133344097525284802713,233962301564917945434128989302559871130,310729356866632843668230300,249914984615784381850534671952799076602,212692057929625910616795628322530791809,87698662668009711132068238469843490666622087074184,6154882267793533346930356730734165266135311712500276597131,128285187593028061604860304810425225622,212692057483959033993285395959386706327,3169281252668872079474821173656,196739374274607258476056057037340283290,212692057335377215059369014069516308892,1644360053834124851057981014944967000494506,36600988642528737661355,196739374185455023761037313553412002221,24016036828635119678110564402598339,217134906104346594319053427592305087957403762918854881814836224877332130796012,1660191716286947183016130828858838329599324225016865250861844652725496484305408511]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2043360695243793104965240561075742924176357366872819928890048048961305526480487409802810705214010791950250126403994652782971567374240887018342101793901396530387395453923799795768747411931689139355721985878723756537332256389489822278370300183735384385329543992583664798759682673138817044852057926080213185035811333096905870731367944607977174076168919251909716772228379621356061246157234399055512659323286217829780014222074139889059103053170910231185867526391023502398421483012115221224776766090780501754283331214406662285109381823470012120224231944707550493713705605863523983775115825494558766114302245788221373835112658857337538951034416798250167583748873044901489804209109248985016551706410496073646287644156247404663838108310997027328805323945867853444021790849022289578228158249696696613780712719587399464899218390608996828193071915142113453045332967020837882364290453537149524202893824466112459944393924098068152618161476183796183761675253699867190503703584230262570521422030982070863601621248157567543861075552058706826025393974329013885422082090075484972477943745420349996991119567523539762507581189597273244172523450518735674467236517280031107014017510860223084365512267428246799755974768017455214262845706004354231320865717480275365958099366092941195889173747107662374709012470024531781579589706458507341738306248640987026732766674808047729533300310896164956411417748384957221693222219202332198538302057363143759363200616558004769019037187175604187917325101815603733583915951054624793579299194697937636226967849245735454545819881259101008161361183910494574051211931971510441200735378678345390972075116396290696388250397388702435138678098837072056598153614646032096244154238263654255459753808039827673084153493452437871494802036687685030148179598054581501246112860438152936977385312265401017866756724577172820379195987279037714997395504452904388899317019811351951090431556608327012431390963329369758188738015622327127360999749841280442631254188186955880588669009178169244010256837794313101219042833268586597247559210967060006683445485121427456477232436360273536637992579070791356680758728296757486864573539533472753468461197730945356818196320188656911877333919678538842956731799036577515351601253575070984977085296190046339356853418213509719138719374255187456261241770144993689022624150725676437172821081118601975424180712269020069488675424899656418164662124585594022952836425802879329903616326351803487006613791506459416409859886987676553112629738460446661670114527350159885210297073366353002550412834130715945519080186050465592893881736215319988571480985446634021928198093686963750808176824836865988165871762162399234844949424796758541706291759160186730762466972194344619072176912371360791506070017913196740516355431082569316254546880197722060658826713391046305827349259893295347889785658091506950340819895624416514130975519225580650999657687172974731493820451639595029752079074590650268008812287752561821960660665693684686896725959710263335477833873187910309630800739811012480167370677242360719586823053978624139142725657611411169017718837967766827700867297222538354598044235076156801042189217541296835882962438574454214452432463829689117528020564871325583952187390)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24015571433298488652639064568369703,196735561181581219780415100482062914088,26936109646286007343011323707789868,220668399459944399538034935507264639535,43162096766047774152942870219264581,2896553964591018391556215411051490582794822,271180036964453118732863071963556090439,24989711368122979023220606944547436,751328401830199965595201289394025873053751355124290158,244597423605431251298635693903765213807,43242750948432238402841872903017073,1807715528375983369304425462182405211591286,29858083935000943687662457752916697,271180037251692689122488069898568995546,271179793743935201531046476141237637851,30830530399284353119650688324735708,1646044440055256581997628437544813225459448667219137212385946952106015913218187688898262569693,1654192583960609349539376018064477175882711946312229085306421463904061034879068470365703475934,1898637896738629085085903587364340835087326007258805232976952543830049294573836101231577240290,3723878398533908730527130325733,265862476172014914599720371986606068454,244597423575720690355786573903255999207,212690516010896621932307325074059301610,244597423605431250413191978365706736367,2911758290802637286683556647664,2341300877963929563555027474510490168103665,25962752089563983969351706162402037,542083852939411859351053928377347116802663180025501936919316555413507121755757588469965681768254773760759,271179956122054270383555546618413191928,271179956122054274810828167504234025721,233962301564954213651421275946368668411,25962682735907564155164629111149309,244597423575720689470342842972034732798,2221506200552036980309000792616955120718591,65624998586360258599208014252019147204648023804017264288302549956098495497283406159498553377712870145,289791500822561956476607493682885169922,311059148824479106845913790120268010243,244597424051106590845695162835050861317,244597423595537402833829644264231375622,25962752089563983807211123655054088,4536095224758220198756466627337,41657524977320113908159717963498964063937754141453,122047429718497046194311240301905140033911867413266,42594189297145527381072347183256340,35374632025900666463176820036080406,24015016763624158979734246875468569,212692057483966287548203083734434747163,4575714140242945341170752361244,1916619174338915858696245878534242788872990,244597423605431251298329449129104020255,2003742094175831463547092304792865820021536,244597423605440923147914468705386664738,277023614357113760446212991813345271315378725489173677656726645717267669424084260833301283,44542568424457712653901311507501861,196739374274643526250824648695112405800,41945152189828673927506035142103849,220668399459952862018772237913366631211,1807715528375983369304425462184607456072493,10544766670265815057580245487241964792448763014180277588783,220668399459952862018772224714126824241,24016036850396227171037260188619571,2552298233192812153364675077324458185266905178056113845040049712865886939305559815968213187673825190651706549412980429620,2733473160643470340087429075765,30830530399281991810323858977592120,30830976061325863755319076650914619,291121134486348403863161126539186869052,200727545010068633427437175704557556542,273045028465835467308969933828170704594575076282794895917202933902122393447983993829036864,1916619174420104918231852760711298420085571,35537218114064400044272287634625348,244597423605431250412831681599424074565,200727545178486508832921899181491557191,1644360053834689409746400777396955475514184,2674044785497858175912212894537,253903155380969617994779963607809233738,24502874109260193320881697697502028,233962301564917944991317048545599984462,148460835663,210382300678202350397391770561671278741917601282329083519704472813584296824404788511871826,110356576607101797108096338200095887757124739273557,24015571422417713554258430401975128,26936099741556029352577140663915355,30506011848043777960030392468935517,25962752089563983933327306921513823,253903155380969617994779963608614540128,30506011848043778158188776342066019,25962752096817538833002882751959910,25979768909565825903,3576019054072689,455856722802,484851290995,4134648807789428,4297396392989557,583647597432,612642165625,631971877754,651301589883,700161627005,719492518782,42837340469862738669863241236419463,5268800961895575607762986800009,5189572799381311270169442849674,43486615319706200879726026239841165,272547705229447393119258073142888918593866773107689999205236478903136614306006378913829778,274536998175086539687879602135476201954268597710879390074998334810709252294056512415962003,45110475893359959425771834543510421,45434994447018386152554990564086678,417491071888430053462936,50950777357238408089,49617549139278893978,138791064475,138791326620,138792375197,138790015902,138790802336,138791850913,138791981986,138792113059,138792244132,138793685925,41944676733798531495709248820712358,41944914447302065171209562179834791,5120248157181329974775091893160,139867362217,139863954346,139865527211,139865789356,139866051501,139867100079,42269195287456958222492404841288624,42269433000960491897992718200411057,145238496178,145236399027,145236923316,145238627253,145238758326,269066442574557174171726875842996137873771427076416114177679222086977117471883726824772535,146310075320,146310861753,146312631226,271055735520196320740348404835583421234173251679605505047441077994549755459933860326904763,2273827090666428,23277204359028085693,37870727537732228030,45041333361668068287,140938286016,140938351553,140939400130,140939727811,142013141957,142014452678,42918232394773811676058716882441159,143087670216,143086883785,143085179850,143085573067,143086752716,143086949325,143087014862,143087080399,143087408080,43242988661935772078342186262139857,144159773650,144158921684,144160363478,5318318563466990818758951769047,147384472536,147385390041,147386438618,147386045403,147386569692,147385914333,147383817182,147383882719,147384341472,148457952225,148459787234,148459656163,148457559012,148460049381,275034321411474613877591462820757987954976900885984286786964789809695031436034127331169254,149531956199,149531300840,150605698025,150605435882,279012907302752907014834520805932554675780550092363068526488501624840307412134394335433707,279012907302774619467278042368797589515172703068055519531962510602747687767169312795759596,19962229575693833197,130540776595896169642472599677596875583438143334335143646846132261761422318,24610511742898672623,27313001374957048816,36537499319772713969,42918886068220688735045050043634674,43567923175537542188611362084787187,42837994143311386508185462827783156,42270086674409139736314939791774709,42513495399111735134625541478880246,41945587930209488362755018442871799,41863963074673623860926996015354872,43162037289307330768059620097659897,8762595218031459531729805416698874,8762595218031459531729811590747131,42269611266746657269405941041075196,43567685481380364176538565123380221,42270799756893072633023721590887422,159526020479776077297451205504743445503]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 295488377989365316063151993818321418462953222416350329897604480567420924622237598416414191582250095183518135894075578265869001553715915930135944681295504784874293223400787416439514156458539486835675060199599856804377389394233538643160926352251143606597792971455078822281373302739477536042946601051308176874610894465387048581975364490803297078270915907178694075491090290899095570708583522655538815134197683193665019216031630520783656886648010416870953411079301618326426565497163353052525783967441900266537088000583538172042271856320838293965463366276871463864160798758964127852374280202225444291568538322653848124547384585106407147906345789445618608015720786524699499813926590396440268751730962006045545450532703820759241712490701828574855397231048419086653544966825286472706109421168362758819621932276980178153437687805462509022669773437211306493013710826338693760019846445397893798011691942764765674644883204873310023298570878180876063494869757007988206423531689586025416388375747909948005722920235985309995954328257977649204635988909614212587760379235769347471894147147748595895399883352412053293247022186120712822309101185438419527428160950151778195245358337561722787656004340780323258718764094781151403897429137027182178247015268392775052039979926395090733269898124045793951035456817917395827051462367247657396694703552017874704829378852624410297249471156696188248444984609212533542435540349026152915431097655633740702816357152608015186638364663084587152990179380835354898802272963146282955290091939166651311354130779953278087993549325618663684546403078940282455287215400002522370579867862659673245134637271401088097664301585529782715391716876108719852835038064608929298743388581196471445239241539504491852710495954737736297303327484883042974912050922818657026313779286886439007254637634632436167343049721225286189842210640435951746680053829942838286059057871847285585379103436874288484303132729271108574838496019608100903513772179338279070897681315092943073932646780117582895757438239865578030987515128587730532568651377311071536480261840399183121236748889547014903445850083967972791948436614794491773539901648759992100655657354989912058023728896994534562643430480423928163824898674552986766689002969476301053449290608068227767814339472403186384486076781002089530692750047015610891805179107657715570421434675374839360370849756759197955747704129734014695163544998149719011043476115173203760234303077120306120756498063617525609519810363499874040965477859026317246893932837807056124567247543450029857347182259245999468447821127444997155174706164402578856921930641697875122309421276075229740872818807250504088909567647462060357856674543365360509863631899065560686072362169478683134082840984121976873580501449096992235856074768455103474234735587210986905285070618555084335107075834728432404980838890018861916237380599661241441504552356674175695095176852747388426692758866991889020274941333271524304546916998367198691748820866144935966609031292609827246035176316907661788619944762319469579633754702076033883557938652582567425759986274244963146931105199766468463924637690059070131894338624100365681496952303103293436947315137970230172174757216828689128221618568604725187311046153413158722706990176252376143595151570053475957901628310223542491843367678686257183858599174290039131995538599245559544118575365843663804277806115166183963773573491889464782534547330490829194206613406598465660087572332509949366319867738640422040179974671690929038248324928547357209738844444257854852795973207999644080627850148025806412297313114410467152043111143810740148543737614598165019283498817062521553281685293641268513245196504269883955182082785801538850342846901906480946128601840048026979165804053486900560296328958546494120069383650639280568908935272973825230647415200843621267124473824206907686658366686448338864)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [44217594224227918884573400583508992,44542112777886345611356556604085249,44866631331544772338139712624661506,45191149885203199064922868645237763,43893095480028267547037878207058948,44542132587345121000604190248211461,44785739406633699313910045381366790,44217831937731452542039522345358343,159525209876696388606557190382930498568,1743472768396169768967607306,29294747940331787275,33871042882779812876,35204271100739326989,25963197756440607443559670334100494,200933159186432688232132377629982083185967854885148585496331415052003895656512653283660815,201927805659254070988693361580136374009120110633817027014944026355476200546752491256124432,26936753373896771997326899487872017,1898637896738651322595233087307146995479153616711701577697916718034888358045699851806060942354,36672854840490146402280107889759251,2931508511770125558515583161364,2931520601028285667213412930582,26936753373896771997313700248065048,3169281252668908119266956416025,3169281252668872081673844429850,2614616409171798506208734876699,2733434475017242671953838478364,4437086614293784211702045217821,4437010451524426632295009489950,4437086614293820249297304687647,3723878398533908730527935632417,3723878398533872701730916668450,3723878398533908756916214699043,5070913132336810622118589895716,5070913132336882679712627823653,5070913132336882697309109883942,3763492480381300689683561190439,3723878398533908756920510714920,2674044787859041417347035501609,4516285764802221305012859180075,4516285765982939033117443494956,4516285765982939033116906624045,3307908780684068547398021354542,3307908778618033211142551573552,4674761435005335321266385851442,2852291226636452418628463629364,4991683760158784831759117456437,4991683760158820860556136420406,3723878398533908756920509666359,2931567749578026538715247285304,2931509719957967308410813944889,3248480404358026903089242707002,3248480404358026903088705836091,216680227991626146631373964474400740413,3347527697054273456135469601854,3684259481425906158215437620287,3684259481425906158219732587584,5031297842006212819711761978433,4991675297235325671585865274434,4516285765982812925730270483525,4516266421989107470946063881286,3288099321908733349558586053704,3288099321908679299764377228361,3684259481425906158219733636171,4575714142308998702819847902284,4892646137836059539611008308301,4734189810446059357422129976398,3684259480983130226464554357840,3406956072347351475513652417617,2733473164185245202239662986322,4437086614293820240499064181843,3169281252668908119269104424020,3307908780684086572791647114325,3307908780684086572792722691158,4595523601084369933857034867799,2674006099871630507778622297176,2931567749578026538715785073754,2931567748397308810611199841372,3248480404358026903089244673117,3248480403177309174984658392158,3248480404357900795702069695583,4496476307207549781085215986784,4476666848432160529054062220385,4476666848432160535651939325026,28559851264043388645279596993844324,41216362206317068411627154429088869,28559851265248772635984480359683175,25962603507745050016945417319617640,220665883688486002845391156710414390377,24015492156778941549673108507726954,24015571433298488742719854550979691,24015571433298488598595869039924332,244597423605448176702507897308069663853,220668399459958907385740074008964404334,2931530272877618485211369182319,24015403004544226530929624579445872,24015492193046716318264766279849073,30506011848043778176238358955201650,29858083935000943687647064321692787,28559851261624356414445016544875637,40891873368057206489992155247580278,25962752096817538851015082238055545,233962301555043439782256570371100021882,28559851265248772581947881634043003,1287202962678927056298359362745851655836206944544625788,30506011848043777960030395153749118,4549711394572603867728902718383357571207632000,999812544253998590460794385441513639343217746919920770,35374939035030261663501614721930372,26936753373896771997313703469290630,3211666669366701461346791100682493295813825672,233962301564954213651403246153889748106,202425128895645764122905654591322145300310302869571520040657049183293744872204254503343244,6147447124812327596330736606671781701749343907118799702654473120191637,265862394982955378107340423002442962070,1644360053833649480873969609304776561333400,36347989618887365047954577283880091,36347989610424589072672802137445533,26936753373896771997313699174061215,27098557114181036642074973939635360,30506011840787714159041206554367138,22474038970323070320516673907528867,2814898823222011153470953464510555282019496,244597423605440923147554171939909440682,212690516020836410021178806148493481131,212690516020761455292052988652118086828,30506011840787713996916018015605933,30506011848043777960030392469329071,18290419860119521846178836133629898497411457306826370114603200098742244087828161957885116986528944,25962752094399687247816819930993841,233962301564954213651421258353375974579,273045028465841802007985163304840524169656199895679027028317716695409802729266736709866676,26936109645077966967116631443379381,106066052055253374378616006709090222466923001871917217854330039,537601629158002228767745730062097144676139585573029941278729402372747902261194563990648625431412025169081,37159692087263968966286125012456634,1807694918770468763362739971478662633133243,25962752094399687139712835882325180,26773880095735248403402004212552893,65625132110003388283286510611375857343520887455642047706591439060997956215257177504161461985685378240,372204367015233805325378681560091399363,26611551471292768566371595600467141,233962301564917944105729211220783797447,233962301564917945138872997732151694537,25962752096817538851017283140588746,212686865177187307444816908431369082059,26936109651121710621469840138179789,2068999877609126981555367684919829447742671,29858083936209868948762554017289425,200727544564406592507241439458740344019,28559851265248772599960081387230421,40891873368057206489985562741314774,4728248030571272513877362856824835262816523481,26286993318060046824709804441834715,1916619174419807806578237947275339799303388,265862475865002155865607695309296112861,24015403003335005581424214561461471,4516285765982921018718397142243,1341090720299871455868478214488672755377476238050759910,233962301564954213651331188558778078439,10544832519685995402344480995411874415589267173789083833576,212690516010896621932289288684243522793,372204042546194121397460360335843202283,233962301564937288689946671139265156332,372203474559489802933572223882201470191,4991680133381362016668612302066,265862476172013705378482625205320029427,253903155390880393044860577660962051317,253903155390880392306648525745857991927,353595011675925481313622101479824364793,4991683760158820886940388955390,34887794776707664004217072038155519,233962301564954213651421275947709502720,341258444614200906683808091031364788934652587824747778,2931567749430452586125570872580,285803329839493228493781202322612229382,2236784873192220506211681587212296225256081891844204546157109659332943515982566358887679759626,244597423536106608213210682971355780363,212690516020829156466243086382749717772,36997412993724048735567014504174862,233962301564946960096377471987784619279,233962301564917944548577176378059789584,45191318289781158529746954191279378,4440750923279661947728269191148490916318677554865409404081542050482991470544808580266317495893522774679983380,19179936804909312769443233098106911814829118742,36997412993724048717539406822774039,26449272401930183902095359579624729,25962752021863252519134941309998363,212690516020836418285482280756957943068,1677031148742631301095789977472634523882782,244597423605431250855607595758121293088,1742442458414731581779862038066639269795110,2931567749430542671314674816295,337644682622688423272516633379289797929,40891873363221060201438896029603114,2931567750906282192812317611307,32453915510862602248077768600622380,3248480404210543035688134415661,36348613611995263976402144514282799,1742442458415276322546730454003616658527540,1742442458415276285070030045950112242636089,30830530399283615249898732911465787,30830530399283615051696364278158652,30830520495764334128664042811561277,40891804034950016725963358953182526,40891804032532165086738498650346815,204715715527663444600999124053932512576,3723877189607836898926196954433,3248480404358008888690196354371,4437086614293658086717048526152,265862476172014912385984982352971142474,39593640672917150180254835660723532,99064255821,397739251164516792961963344,99062617425,271182714529760371142857923549102609747,446096283949101959950210390,271182714529760371142984030935738750296,353583896776798888393265819896591226202,52093929536524157818206,269076216746019423021041719482753931801778300555976669704917467351764930229423564921083231,33330691951395931067989493875509119213205099165576123740626059902186222619392978556257,14274088589428934525289160130143254015496197474,537599988419463238444833551079554287826676786672768549995869745055662761794346216738826121701597206648163,271182714559505990934475874395163989350,354245183993966258135752028319805183336,244597423605431251003613933501154858345,26449272401930184010181749831210346,28559851264039846780347651235779948,289791500574969112473386972039515608430,289791500574969112473386983034631886191,289791500535351403996074101564446774641,73927782008697122492076756055712239957517621845118188124116342,26611551483382321910427464744834427,337644682622696886934710375181049501053,285803329829580036330057194135986017663,121319087369427989526499044688662689905019254314369,279012907302759241713849750282602374250861673705247199637603284418127716693417137216263555,36348583901434321181318742463747461,271179793743946081863423007803809994118,25962752096817538851017280993006984,212686865177196978851373818865549481353,200727545634048443732645679314963469707,353584951521513355536728045205090014605,36348613544293647100473241506715022,25962752096817538850997489246410128,3169205089899388377286107469202,27098557110553816461373319265326485,271180037132861326126063841157587932567,24016086405474498940258565040117145,24015403015424706445376282910922138,82522796207445716552608510330168410212945974171458776581703606980729188523209356741421124059850386015569521513884,244597423595539820685468820750049219998,244597423595537402833829644263962875295,36348613616830967308897254302586272,134472424418169405576171984580398175376384029889953,25962752021862366931282223063635364,212690516020836410021160769758677702053,353584464743682867896637870471059150246,3723878398533908730527935534504,29858083936209869507277086659188138,13046170502201543743410023302569245081415803335084165371310,24015571421209230582608956893566384,289791500624483086086589599843102627250,353584951580955029456525739244800513460,244597423605445758851427173776336655797,24015095995414188626730668753360310,25962742186043669632272908510729655,289792230989307687936742755783931467192,289786957275600183955413381805773591994,350936555684355638941192705867319154108,25962742176372263093350481607529917,22554663466326436531393935880426942,4991680133381109777697224824257,26936099727048771907200412662764995,244597423605448176703030380844132341188,25962742176372263093370273354126791,212690516020836410021178788556307437000,35537247862103076625400500556862922,25962752079892577412450068075025867,25962752096817538760938691644265933,3723869935315211557992236619216,271182714549567412066571908728794912210,36997412994933269685059215350306259,4437082995780556760633517315541,212690516010925636152086164764332398038,244597423605440923148112631487037478359,30830520495764333570149508827223512,30506011840789780536692823468316121,25962742176372263003291684005385690,353583896776796470836774495817057768924,212690515951494842859830994535776785885,38032207387578668495486305316156838062914863414085668769581387028368992911456949288328325957036141745446662018526,206045106079863439670147300489048036831,233962301564917944991317048532981880289,455767690506018993347859940,220660610242190476886619678899851105765,3238690286694770530359818111454315701677670147555866457674829401984254425193092584,389920181204546032690213991852919657213542272991622016920585253829663485171180,162184233775764140360870569237741704686,30506011840789780320504644432991727,244597423595527730689204753122289227249,244597423595527730098908942763315074546,253903155390880393044860584262595712500,30506011840789485334709255087101429,271180037271499730046202059476307809782,271180037271510610378578591138880165367,106870599819564803237099046924638127329460064082478414913672697,36347989616469513300632327317919228,244597424051107799771622916636940867069,233962301564954213651421278145392121342,40891804034951787901631408023180799]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 109269452503137744248305049189907265859182679647685776929644583457473351253910495280363209573768581610021341163672819092619287630517826580301369230468618138512303016616690947115452142467626336675127896936262427398577364546861491777210102756266964666191674627807534898286183806979995956612915487542036260811716251128302736155322243637081789416357028292736494445658553078120303765132512496684033183890788837781634488672747090455275723322117323996867236461776638347263020755737367988633110511472542606422004587888659724482338567512265041210759071515933936365035244598411771342496541236562436374666463029830172336358173630547683823993956961278931462481009665032075488560507409847247627891233781734473395896117946558806340980703745667524472331060139138314292484341665542907953178350284591425855096133143000586743903740149412409883911350070144500705688282848900148854241200735051937227089035055893370553171383984488062316604285690465833504136127054870392938936481854935508272186577089293750623649967167084270977557976152164479217453776923996316554170892048708216185981501929769321333715223822843283569303788148325848640901381878099917662206808023647860683962109468365502145465525887114642069923460979712725017087072993216471026389583870874466728018473509094726884215635775682704570701085104187621127792400138935731466149546030011014272440338161013441878490598717551886406349434140825737155957313834531232850507686309845663863581507292690600833072256828324416522794428087668132754401857448540311664002733998734156865852919564078614143423909588821121183492601256919806712153095755543260603108994068339993746868724864750990141144291228775742488878701168881661230348727693928313986209269049231763068967495836054594695757636601867417166956553362508580290582923090348134644671399071034914561191974716580990327123635801849669019961857093657223444383596688037028952912298391459637192631886650146829616755298470231772394726010992810420718754735671922041219791766750431841051017089464264025284584763958592711877508284035973385622754706562912574539899917332418276492211305745714780068228540816747611479358185040368385771991769685480979267273881162581210155846088029287531818385562441981181944006909166349920585862998149515812840416318969017577798775216850086044310808728903734581441111167492232129841292029332070949868472860797254714268803073865483577636076609794912825663442525301945602119689287530964824922266158730176486528409896660669374788817180577096336217119053408582669276041269900008266945014273889764485891531317062606717924546836454321230994243441578145149283664270681544599789172502426256489031726184670048905727346074510210164228591163010144271475119758730908699206725083630012229900134980677814462966906517117285455479740889636760201392012364973702590679869779416916909390838036838291187960869711674338607260752136678614314692665613642805321278592047948555483310768561225864200995922480569689468803942400240426287348621387695948755557504324563131935392355184666963808174920485249718672611355215614425273710320228635002923155160251278083067493448798941392748942434775337649681614902057702772489095509757587971335839803044930148734912880005066895218414258571345555022744632190820882225273812117622469791245573314877633618981779556215052757383066684130303923532843794301681999390398466664587775198054680945515647549003603897973662219918317234742769231203289441741039990697469910862536620689056306942998444856824950983479885772368122965821056214025449821549355186404664131446745409958316109601286620249189542181572551402558788564825077080864610925688022120470398880066365054758602742077238156379407119267899185736357902401108702201671632971550997260670163383120471370200783063248021976773886978406919320756456580202643370665323944984803567216886633307907600901172494857436678887627207588624780060808931863659698864147688505761216420653290612873457814922741993570374684007904188081101049133110961446082435381273264024412973863861834217673216630692258237637392497978390943543301477001651711562114924673703390598685445580627436935313681318684923159530378536458980743002600947260183612464638827741770117541929904143981482197896955392160812409620073040652911639445464296945017732269053268417133986277242596527120512959830721947755248557083651315392140428061805904954)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36997412994932974555168432090945025,40891873363218994166107038874834434,40891804034951640327678826399929859,30994037522091017587401644041541128,65624998570063970545698514033655434349175515738192279643287837704038808626783490991726978100883461641,233962301555033768375663628940072195594,36348613544294975410161736666748428,244597423575730362205065333312520099341,36348613616830967290882855793104399,271179793743935201530920368754333062672,271179956122074826697839982942993782289,24015571418791378817263514471896595,40891873368057206489992154441356820,227315350190566762419493051415436924438,289792230989302851790598324310127547929,265862394982954168886372903193915430428,30994037522090575153807239197201950,271182714549567412066698020513477563936,34888101777375073651259213396514337,265862557301653326992522551957706511906,27748455873704414009801307895043619,265862475835275876673440246468148991525,33103002145452433817909320525551143,33103021987555305858152680596969002,271179956003212031039557772898600752683,9809073030409635024493663614047938029579775038991219824173,212690516010925636151978058582066206254,212690516010915964745421159140854601263,40891804032532165068693313815287349,3248607357655079649977697572407,30506011848043777960030401059362360,44785739436860976929011275919660602,2941499083746621057438617540159,244597423595527730098908936165708305985,30506001937267399876005604162311746,30506011848043777960023795399169604,271180037271470711399096540311254210123,3049095516132774056459739129932759820211788,244597423605448176703030321461914474062,36997581374121425610610668426499663,26936109651121710621469832621758059,265859879686846611030567468710196942446,271182714549567408672370972777689912946,54455112777958980425331,27422946905149826026989546490664564,231767321379229897777738413977923217221576369227502633996327357934403809928837937676523125,21905774902142890622410794853308023,21905774882800077508576728058009208,23853123972658047252902510973785721,21905457970150020451226353882207866,36835133924361464179372770690438779,26936753379942138965160792841164415,2931588309728765365812755437184,29858083927747388571756916077008513,25963197755239945819331059543709319,3169281252668745956693143197320,3169280050826692261144004302473,25962752096817538851015081432749706,3723877189607836879129082041995,5239044458524485725745940960908,5437272044353652465894066198157,5159845313771883211573554452110,5229169955971864506967905408655,5397655544949697129464526444176,5516497788721093635854842369681,5189558292861519477007419119250,5120233650661538181613068162707,5159874335076400882013458011796,5358043881839388128300522247829,5476883707463961467058070394519,5397684562711358952885683885720,5318272621038750063339484911257,28559851265248772473837299709253275,24502874092334789106400322591856284,3248480405686318590380841637533,2931588308253061875310080956063,244597423605448176703012307063404926624,244597423595527730689204753122020726433,19472281970318615811316161153537699,19473292221276414624823875779172004,16415090871358570016622556711474384443064456870,542083852939411858853548485247618519775334776747824317754480418649810699208493778636908314101876730730153,163707363317855402327695093332853109212567240611498,593311274669,48552154674371923908270,395347935387545229350693881775201902894164303522823918359934828080034413123247,55635704398676391728816,27422946905149825990960749471700657,26773830569670458164952863059580594,8762595218031459423623622881810099,43162017529416284924488251405866677,41945072953197184699051416328705718,43567665721489318332967196431586999,3169280052007283877461758482105,29858083935000943129147924842583738,4728297049178066305686955455784187424462182075,1742442454764274234044086929946928127186620,91604100537483805363338241080519284334023951082052334270224062,233962301564937288689874613543615076032,25962752096817538832985289760184002,231767867769688984151843952502847817561798141909844303790261448420926053524801309485668035,350926495242691863256592653627729188549,43893095500582367861899587016169158,44542112798441774127815972010235594,3169280043742926342063968491212,2373971973440353332822661843203198518171342,135573313231,24989711405600417246976269611570899,29858083935000943165185523323410133,26936109651122596065189777316910807,233962301564937288689856594746522212057,33103021952493062383989320865027806,28559851264042208053654481267594977,30506011840789337598651277476894436,271180036964489387983281088936362645221,2003742097826675112654539129552406140327654,18056743301699767335838858544045326456683340185412205244795439949569545167530603263241597703263975,3723878398533908756912188167915,36997412993723163165631924591138541,9927175891484836624592100392435101918279328612668800028660029527467143838211619149768073870545121565089044208,2814896167119304057994264879592596118247153,233962301564946960096413498585780328180,2003742097826675095729134933127210449934069,187094868518552987273911242206696292330625631655678,2896563935017990779398043879188531699062527,13045727517036719166927110706241671148081301497456006076160,4595523601084369933855957096193,36672854840491326939714692990801666,36672854840489556052283616873846531,26936753379942138965162995085645573,65625132122231572505797548626770221573490992820131118845051402101105473059015367034300090028382066438,37159692092102476149758077211940615,303081509101033622453000683732127029000,337644682622688423272246417401647568649,25962752089563983915312908680468234,4437010450491282843585693619979,30506011848043777960030401059264268,26936278024267008336379222115620621,26936436480592036955133001238615822,350924061353539424318362089001740211984,23853292332503390064619897254680337,364890367446768142612498218911770253076,233962301564937288689856594747060557589,233962301564946962457776897199837288214,116933333969616434252208668891460359412122296522519,271179956122074826550266030353585805080,23853123972658047252902511779092249,70352098148646153265026231912491179292551271928258287570735641015049137581612747310100115351305658678421680658202,271179956122054274811332581657615800091,244597423605431249379850051064532735773,2814896166957044781165346664106196923914014,244597423605431251003613896115611932447,13070079828989720593823678557656078260875633976665461561122,25962742186043669650285107191519012,244597423536106608803506484533162972968,36673023200336669805618211311753001,2874769910851831490240979329800287723788074,26611551483382469574447648922146603,40891873363218994112033057020745516,446104105891033157854140206,99063469871,1644360053834124854685791491456983064057649,99063600946,1921986594551649649267268345641602916652853,24015403003334267657609265698477878,5492844190485447630622003912992665976055634981410142525239,12359349148265372008060918864127908967869342491816001705787,33103358707245695955364507380619068,2236784873192146399274569704847225139923762032509391050661004943895218999648739702450180691773,4642603440319390244259161095198274154862830296789590698757232840796476241353628142489403914714107409019803456,40891873368057206688117553503115077,2373971310124390039708249346692825772103494,18032174425118204206545663776421348022834206498401740656795664632501357994606875219783,4569202525628872743860517653659643835308596268171713939570794288824125672901953930875111354110649995385476936,3733735970368301969457898133322,273045028465841802007985163304840524169656199895679027028317716695409802729266736709867340,270558412283804627606136111824397649942983059443851012021728055166732211134482097079686994,40891873363218994148061854039775059,36997254528935653899748888864331604,341258444614200906684619427034428554374291904668997463,45191149905757299415808976963671896,27098557114181036642074975015212889,271180037053621070811828468729099589467,2232717268080996319112191692275469817993750395736167657555086784514653954234353698652324730716,2874789849028111927086267061456296900630365,1592398113203467605506002197920665424342311722075395934,289791500822561956476607513468725761887,36749247195018736310113,25962742176372263093368073793869666,47371563053654512605027,311059554472671179879322269065293731687,29938936276057447385418354583803754,29937381323014864230424498669721452,244597423575730362205191449495249262445,33103031826998123888513881238902640,87987705036732405075616722197387228625768682339287801393223541,253903155390880393487114028083395925878,6154885262410789754812506545413178521960051613177848862585,271179956003210821818590253090073220988,33103031854804450847416890883315581,2248360270018290800717692245888,348932653486757012514218377358037030789,33103031852386599208192030580414343,1508709612825422694284287068081798901261422598324393870,957897410901021705745148661794061526954348997880780695,3010956639023573810262206411540587285583768,23728651756997257606670611974538151863644133273,87697814994671581604086595267897667104557582358428,406203443753543622671653661619766394255408364585227721238633976580776269027232,1306799945848732230004038913642264288827298,1306811908900684379844034598877123499268004,253903155390880393044806541060623800230,15577920661409089415911617509562280,1023778252741565632822899702773044171239086309555410860,3723878398533908756916214208432,426767639664309891006306228,278644593414998471914519520552975559707385354088565589406387468337572923709374,3268295909090913988742438033345,35421351767334236493763,2416733410593332912086616512452,2248356640289046589891889731525,2297891170954313393351990286278,3169277632975053034082530236359,3169281252668854067275066939336,4516306319640423952865722374089,28559851264043978941072362708146122,5358054767337447548324912797643,244597423605431251003487779927513929676,4991675296792387605841491695565,25962752089563983933305315077920718,1306821214064502923246056014986497458444239,2285673736624255582976056476144952315251340861735922377888343711308111568647148696446353643472,4549891071638355204385110300131858758770989009,1053712003611705592291315170503120633263531596153526227,1592550110132024382740481360176909799977499658362656724,370018415866882311601787728804551423051261494377215044976303481578303416014805,16876707997218406375844691342530518,1910859116978769441320645807325902351406638257467436260695093374687413289338863418249773684695,14604483842678171126063670352779226,10639546972669393220787349171901308320487392,25962742186043669632255315518953442,26694028038038880557350242817054693,220665883638975654828929671084488693734,220665883629064880959728941110247462887,1372162077331204079098363712612887889188841,271844407573464186166708255270979114989,30506011840787713996916020431525870,10544766670267242386942714080437441313313413175732075927535,1023782637246374174374468139226923248000974142375565298,25151990502776707549752960349837301,25962742186043669560208717403035638,10074257688958910849295197069557751085579298950826702228967376911738335086600149138890290714650774732774938615,26936109643867417779956117622102009,8762912169371864912962428359251963,159524641919735272673393884258544392188,216855759212909825349220649105952427177045746700193437898627838615756119251283824498972670,220660610212476288280867992875078916095]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 46519916006383572068467730537030282881526903315553365031135966956693548918936270634312661080627221332710474274016804755229434228676568946780658476064841846916519734026432595205496639017992140898958651031596845560137411501302276024973552598214322871808971831097076607846562209593130421978558864875637650774016821767780898761181040736609929324575128803886302148502949635133894870069277014038923421417064811227427630217486410423871054570771350990619079737807600194179101386323286916019846842984056790892005160097905319792853084771933864921109373633058189361595935116614242467630805818091742544311017611192389770002258226244005282824419190290573321217939695321310635123007662559332499676730136695891560889130382095194682219804008923116322032454279559249764096068354627694143596980718591321951391358253146889807806563582402496656080419485438427319491518033204944805572459069787383886309370395125066511035948907827721893136195908922100537693478517805309357970659026373487694767903833678213964308183911127107253370354298670431190689608048759618392154894898197650030353188825205729064641481003559201369486793829539493408001844097068749143630143954481562960835433922613561243875245136683602644678756797930024095908510257301140995584417116659743240091745435214429214428611146795572391493260959661570578153396352332843111400212370794638342720581383180825205145181560535574257656991922092236248435002787083242069422174210173702861607633268985694211325785133407290911844056158246927045379267967756026931319154407863893293440909663926432956136609159880247058704149627719727962114278427142962573588063566546048728675230824623843205887783690909487115563549293833493604957116456410923312942709620836326423575360755324381500170128661927812325616524625895335191743735172384898896275831906932551047027950125537567856070931868636899557466614900690278448556508285803022815589379029115610655117287666563536775635338458748732443957564558470182654759227665872945122418592074265194537535596193663664477358694810458387879954850541001979096574619184680786170863839841695394955742016275294262259791528289708259856172937106863512624967130602993051705302350052379049379072284061816120842890847824412364136308051922011031105767154981005223064745889937783118063927485392847254650030390759015385771174389731112042755344272918952425351976576099562898400856991858548990545141091657628501035525437580520802864727695447458483808619321436177871181989789453694576733014541946143449076240249559184381335681209211923520445753928636593476241817972021644465126115583797573042494519160365146419090582419438629982516670636819866944482166246716521812508459873859354893111756266477567112235648184553815299701575309122789282411032743328211246228455532848808453832429145012424911122702883032587421202950532043963854972473352663520795266063121064367163073697475603253166060493557191450986111004884636245538459214294173859861746015647516710271361068753103967750491093604911084615268744913046355758927878771133975508886425990540430949357142675304342421119914726179077603642648041829109319463770947381121559391190206513864302028998634198852798988191171556649275969087935207824557348289629047023200509695617011841830804679411084203770370679357730025485402104910732058637149736995102578543954996242871677202566511456106870630627971920932441856086006374573555776578330239027943209725720190716538062889504264540627397229096390477311697316082501700597890355772842744233086418894682048896444303520457714407907995705447652642871384438748834740892423975717945311838568444862575253616350242333498563043920720020185420287024823468889322203158919578958902738039986593493790361839850146192011772896661386232678650949041064323781691276541120005818688948277845563743023404384934726723940064986431501881896979977160113893761170927714932654716751288021988091440581917926610248729605994736892517542604299955496834430917195514907347637276075021881706103627888621053523795897554899154960321839555261019710670381040577618990616804359959276690249497299948079678333836648800932775385611393732387650910641523435633845955703790418428395416117622375368679786250105332302248300758)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [993845963730354090201972629828691740098415605212878848,8032388858218151860399957738625026,1069699889406013868998261839877,343615579006593158382684746884321712134,1211813463316020095774127781142829707865016035986266208103564909813600298462752313986636529669638419748872,1861970253546741762582571846493858406720569740832638768114778980353822193492542168421688776718,1372162074978206872122237439665054342191119,1287202962679106736687261877935975113250463131167528976,59462592938322214770947147583897566361560755379391235738408980,28559851264043388645290593990744089,141579090401137039014514891049058801692,107070094093786744646081890695130835763606978691061906827188255,128626952999588363535025632936630347485101756389409,30506011840787714159041205748668451,26936278010966315509361283783071780,370205900027974678770231356408006350885,8386791446458905734865920932373270029564791327996053133350,27098339224645602340967028900698153,1644360053834075383029894745736218262575147,579284300198148244279009890291325492694439033891186931847733024813,26286993318060046824709805784012846,122767457792530798663923832670822087282292139129459652546434539137851574711405297983009996727145044018,233962301564954213651403263746882574388,271180037271510610378452472757127747637,22392612131991309025996220290668598,4516285765835347066117178300471,13470597561013775813060389541119078580929075256,33103002166009043196203233568364603,253903155380969618437501821376838473788,253903155390880392306702568941386438717,66263839466624786077758,233962301564917944991317063940373485632,36429148956981105958248067685849154,217133691046495444975162764226818092855478769461998934414295834928816749025349,36347989618887069809970804823988295,44866631352100200764527135483402312,159522208010750405368408703335570085961,1113570717251024817352040514649309131933785666025330762,25962752021862662169265993107380306,196734181541972067974628985725641660499,372204042496676520563914927684375877716,24015393153007870083274670648596566,28559851265248772635991076624144472,30831689114788491990253233103575129,33103031856012343342865699922679899,41657524960963959850114272443703956408225908234332,353595012795028115630153512276848646238,311059148824475478297567515156626937951,271182714549587963953205421798855546976,3288099321908715335158465960034,12947516120026046677077149256520357755266402762425876420709,21905626349338176376777806958401638,829421885018176231448334187833915222296103708946266840945214101611,233962301555014424824607952337401550980,1022711431296622226904753874956694207999013329713650740990539407300462351914037392977174829294,150113431885097380611716169376263725328273457040488622990897961479848421440717634768330313065113426163,212686783750385253642010752775200610550,5885330690494744802003867594217894517079187855859409230077,87700089915689788127756653378478447860596681316611,265862476033362000175401753332527962373,87700089915689788127756653378478447860596681316615,3169243775968500065764688533769,121319087369427323371008308165183199401885728610572,3307908780684068553995091122445,204715715527662235232439632857025091854,3169243775968500050368572725521,121318909317378671503323434323914412153728417143059,271179793743935201531046476143653558548,2373975297808347677849115158994580443404566,3723877189607836898926196857111,30506011848043777960058979771652376,272548373140455621411055541994665629170668284980451358471200136976089788733080266466236699,271182714549602470915340732974861392156,8378052046676934708615810990274778439273390397593997921277938004238718940489011787512993659590990,27423036036831769076487460338374992,24015571418791378817272311907096913,5538277073532143874393921832105369221656620781774533986209399016210896903585947496717788846608482063261868658569794132310,27098388747080072859314760584730967,30506001937267399984085400833792346,4745496987225780777079217940127560882214379240676041065312107825830237,14571699121820670117821860910447187689260760403834497025346045558510032462860576201101,217134905511175107478314685747438190180618392392099132696509201166788064287157,124842704015706383186784356201272801916910462914022124121721248407726969058092502065715708,65624998586360258599222845590765904275717381185640692138078485060267199603557181065072389893837134333,233962301564917945434092967101806713342,10005154628101880371722568606379724160458740485233213970943]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 126613634205376030343345023200748887446447327713145888311885403744375328119615119903695403379656586909573248138090949547276027265947234470293738205280014108895123119006774352389913808611729273274800063935746036402349074140272149296597113413984744899437353459932925717187696986448961608608193600450342536220788710564739262217925479299455198891571023645114736997625607457314704194689416691931149274080367016769721824215347129422174801810680126345220210040856451414771183247829818509010387993969569597445295585483059710503574781305958810591484515366679124574709255601835100341433263284196374760736690925706351588299406115478733221526707902180238917104895629154018633969429717390967337601335754721354888002256907496520534656271535980418024238449787802671675127410499929543062686452744134601410435054711193371696784919997369494356865251169829670696609710799605585046175758825233552176808671638282781601724833327649406682499979806597943192626048392587295049337605816637667130473800615687026682676825001079056837076251541515488645655466972602701511130063273936481474610780405680623729256014829955190241830905705375536892678439800455597546832880626020031533496772304340324109425648517246524879604341606404466984438792911477592831825421827367987506727450400522535518532687660210655247573999598442749813346725848761395910700705409268055684974632099904778681517894597104035787082206597508825913402145993976781101953618920336872058252338377727113514855646326160029493065729715212886310756683361300498637650629119608002247892768474481249834254753559567269141831925371444439677678560078220987347969841493591426546451062861291470480961938712811878217400589185946182545766580423445349335851964403839817281026410195762489954905522130382800551875709516409235917302369922529774887912796345680136014586798497160857174147872859409492862126021919234251559401131801740243228507287424165991000311543029115051252814064684453470168955248232949926554919051364278231140041794145690649025189444797317445855991296634082569376162445403496193541310611019957578118001047071517404961966627408662833935852869488509024095941155148994429531805340607346321710096540665483229483710869932168309918103064079404107516576172000954636529216442039742227651538415057409940786903265122992438499992693368641597694532557778362000219754447049367015867766100853583904869537527390478570971501448805714864285085032833677870093362702256720060161509869723666817558010919482798314596621172079822722539479520925841180100222365317392549222007526016021095934364117031381424968047804942001738277544834865963056368365068613389721943623159769463092246921323330677517865455953218390444971843553236592646426872003268999914013092826319770707775922448939095870750329075737105850883825085107140900005292185232860910952889093374549692789701211478951064591264356816168500248227547448135754693384485864715593214208507351802783223153194043450986286837442147523783682847420116443570294944146915124548217709986083837734792839806389291400179590238047962441127540613516499022334967016114086304586607132321982494823187154501430727043089254416091408514170026815836883674238049727551692890199558)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [28559851265248772581945682073787069,25962752060549764190503218990455487,30506001937267399875972618813479730,124842704037978267851024393164775283564675277690174522734022844270453267160130278698097463,3248480404210452950499029424953,233962301555014424086594065402703125307,26936753373896624423361110571653949,27098319412768532356438579984407359,26936753373896624423361113792879425,2341300876746955265890076960502016124558147,2003742097826675112654539129550205506460484,2003742097826526539296757658781228700441413,33103358709663842742498945082858310,25962742157029449979516414812232519,30506001937267399713873821238074184,244597423595527730688898475362279201609,233962301555033768375573552548136000330,40891804034950016707948960175266636,196734181541973276900448600354816367438,28559851264042208053669874430384977,200727544703059504717698561060331887443,212690516020817067208064954489512500054,112543654968936352920353586962009383450412436822872,25963197755239946611986586878253916,2003742097826675112654539111538006020234078,13045727517036719101590237639160722680409099958580824579008,32453915510861569230414072198470594,568964071222295384668673209021707625817819550117421705990952746579991201868098132723346490533893644590079]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 10978844385007348534035577705777372530456212555679567224910090215185958831255797063405035073662310680440813612210501914775134735915301502439418691284613453358117622728020704147245427401065203153227407741891089924137414326381140884239656377143976408614178190704196374306814982597046859982558181565580995916417630643878889857498567768824912897085559266414773239114267841966132980237774587112830979110356011384906475446929273518684546134316958268436758208496457369452385697855973526779061904792392529007875583007010394189414133317044037170256084728871418411911734191106269500554900041841470964728482468009920007643882268688646787630067731376955150941927956391750010270689741604113598084234142804904607550604101365315411403310095987897429628102903530114777871903308573977322711911580179077386882423615040282767785866701021282300294533263971549028456044224417131425357551119839416833614098306824770201567698158443510930041005395748649728011446368570371577568747961347365611372627262527327860606731062249785846262991903430738853464815221252099432231158188369684688685160435342598909930511827866086177353966890348605742427650388910245793927051139599192729326474323661862630951932592778336003265497732487249521857936324765979065743895633054743952140220641759345989353433455866155524272580979800275490143835828670751194364746824912479439742691074768879812941238062760910603267199364363074259126177077242660262406243003616857752093187090710223132225826614110782195176996053156031060771278549192417903258721014072974320688841909283030594121018420785829396424399563689799274742627302502072522704264641347686829169159958172458979124033124057167273615066519428492176500535872206697596776803700889518682902895498860020155511861012184135059611645820706323948619572815376654120978371263835039281757871085282230584237512131498540424467879383109184175628004765773238211790555038434424018631730377669965825922206093005593357210787450159807666866105970412479404503488257028359445272321794840848856097521121060386914273168459485401897326519641411030000450296600783227776440646139734903044353180657849765167274615782313473082005158080925441164790053704412868804942916819683649661232660190365498407757235769070808871820961721249810791999217119868615097505662506785777018660734740398590296590984651803436821835437826594263054569680201474033390243840754569164961762910639505887366609170773663293566917134081872073499255395068256495956793454831591098518448181728983502655468331531709196381464502657355046071678511313554617297074378824667957966902100589041847267087418300607503869001351356533424090919424222127320303739222915223794837941982972869206398111082206523264795378135293040757187007661104999232154673867352599413236975577282036127378716606313406883994947484570988883466561172009205429068678785872153490933536725543137001060280578198364440931957978761606675562562824947374669327022577107981356305982842802249484800876632289015628504816894219839404672818248)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [28559851265248772509883690526350432,34059192785980579469584292090567938803196001730220676061095489555838311726344931744870,289791501060241607873256039778228804712,4991675297235109457012913380458,1882544194823223809471222496243734366374558274025831215487149296835527033537797230,353584464723875827563219691251489119344,206045106079863439670147307086117805169,220665883688493256400344882080453663858,2003742097826675112654539129589789535673460,3307929335227231365466130160758,27098418457641015708441358163713143,265862394982954168886102676221156924536,121319354978374359577964099074269142554329829448827,244597423595527729065458856503048182908,8386791446459307148279494483589817672493698998503160781949,40891804031323239267119471429131390,244597423595527729065585023263849225343,233962301257905187880734042928320617601,8386791446459307164621688321205909597633391731145409928323,58862568374311256329405420677104155423026272332320249501718621103188974725,244597423595527729655880824826730290311,26936258217225494326579274665303177,2971905313091994004584976730054410401023516640357904271596741381678122744416410763,200727544703063131495139386151300013197,25962742176372262967249692041452687,265861258920425936322660413900134554768,86382728562829615009244046472673070159871659806352079931841681,1328608593064991692509823165238138918018200,41945241321511058780127383565474975,252563705030939839641123597313348869280,30830530399283615249898735058951329,244597423605431250855913840532782488738,366887454814187672286943430155610660033,28559851256788653135966705682488514,10000865734341387952656267306217924330929219400490564870244209214867337537283567123574157087702939315900357828,233962301564954213651421278145123622085,3268310416200443119517873315015,18724239250426205329649024985537155322618028800471843450799607252400752492309956377578199689829577,28559851227770596326262297649487051,265862475865002155865751830288581270732,5516518345920857878089835912400,25962682735907564281258820534017233,1128935252945253627286347814845824890821453999574227515593552727186618463757619361832825250806525532937433,244597423595527729065567008865608178907,244597423605440923148148724055730855133,68633002354129866268681312485950904795606260583102477005455608261937011010133948095175065104736689375,3248480405686282557185776164065,68633002354129866268681312485950904795604452655197048752973145998566559646796661567470773637929344226,68633002354129866268681312485950904795603448269819658796036990774632996495470867301632815295379905763,68633002354129866268681312485950904795604452655197048752973145998566559666614582971243338259167812836,8378052045181868441001136778070178808057184162011358490353165241986602535660403963397330299886821,68633002354129866268681312485950904795604452655197048752616317739177758091000768267274541641383386342,8378052045181868441001136778070178808057061556374470023301342747264039787273634302690758995582183,68633002354129866268681312485950904795606260460496840117791399598813450521660036779058574837403458792,8378052045181868441001136778070178808057601042703380600637100768320033174851259106692819157359849,68633002354129866268681312485950904795607867741826093880419145827631324062563071335494716870772235498,8378052045181868441001136778070178808057061556374470469316245388323958568852757275941175235288299,68633002354129866268681312485950904795607867521146735995731133892469906509620936459912831293865434348,45397236922673543643129775822947772578786293646368410210824673586822462399683950024522024884592836069253798010093,68633002354129866268681312485950904795603448269819665007775777690359200436745221049804445450877639918,68633002354129866268681312485950904795604452655197048752973184111521207355771626111679087431087398127,68633002354129866268681312485950904795606260558582548351601386534849923102917799891370184204800335088,68633002354129866268681312485950904795604452655197048752928571732753018637352599635237485679982255345,5871918698489868101588174529285227478361773856655931540744825475463344737892699297290527563976566661156281587,716786950499251477244650211094388119917208722736148113690241939813375303417394617270022167749265536949492,8378052045181868441001136778070178808057184162011358490402171220059749078281991098005499643272438,8378052045181868441001136778070178808057184162011358490347726041514697831963725960930160237714679,68633002354129866268681312485950904795604452655197048752928544508169498400513590130925476914917383416,68633002354129866268681312485950904795604452655197048753374602968283076763285549212100760032606526713,68633002354129866268681312485950904795607867496626807341876923047772095545257701125206923378363047162,68633002354129866268681312485950904795603448269819665007775804914942720653766309150343889594704043259,37731392068771684628587492630210003645831840558752425553171961362835777483401921402831679466848574044408643689724,68633002354129866268681312485950904795604452655197048753553003487347617555333131948013368136725273853,68633002354129866268681312485950904795604251787941516379188703253305017001471346292096550788824931582,68633002354129866268681312485950904795607867447586950034168485024822861411452341888194510153926679807,68633002354129866268681312485950904795604452655197048753553008931865488290348547362007087045016657152,73927781769238843943162529194732153770571729928597474441698562,183035107967281331319512771169065447016541746371393716166524859939589750623992885052284166,8378052045181868441001136778070178808057601042703380600637100768320033174851259106692818888924429,30506011840789484884316310222445839,8378052045181868441001136778070178808057061556374470826193508096499280435590705599789334750403857,244597423595542238536909889421744446738,30994037522089836995798518816283923,993848156205877428237341806108847068824440280237317398,15421713101189880983206829660294856957743366124457533699000395888823270061425249328407,5871918698489868101588174529285227478251291978757496452259856121574872214185840634897549612290525581824597273,68633002354129866268681312485950904795604452753282756987541401827496039294979081637795698340008140058,252563623901301425181817647341434739996,233962301564951798161055375507745414430,233962301564954216012694591572492164384,149835152868896559228020710441058513451099138824662817034807165035140889536317211274024387421241711905,119213642677111642967953535513728656707824778543744293090864948401397125283933926748800382914449743138,296517979444921838712962387160866195300836904047586199417538947625472727316660289956575692928099176045941982106331092095191850277,999812545012223927210835572253728060613262038123257126,348932166708926524136348511668171513128,37731392068771684628587492630209996231518632528161438947425870219027890716563318787724451950750605873523453959468,8141586158628819130934744450660123121291832237798641999149,212690516020800142246590349681066220847,68633002354129866268681312485950904795607867496626807341876928491625352282380658602748738756514258226,87498407043365658843341090221482924792934834297284871927857017765824009543090080755398527738259283252,244597423536106604228281591096780561718,25962603507745049926866827702443320,1916619171904739492078344713588810959592761,66695873811487286320617426540375675696233709014824008359714106,127827493537127077750085345593252024348133536752586654508487736900020127094415676800081211,16414655234823635191283593362581036003948404029,15421802053944499650593153114075195623407899339144156453224218779056379183999173631294,244597423605448178474007875107308215618,2460506826386138106294292706116531029912923166011567529955474734282588871245012292,28559851264039846654222670534548806,980516218044207988565208046919,36997412993724048609446432386325832,8238815992433852386105416514945673162138809134656631261923910345993044345194347455926753576259243191241383360,1005748471906460750219636142447853691723225321071302525786410479014617210451889656600111179697002154925522,67493738361198784869310445696404973379710075997580709915352761862381692509685354500944264100046187630691528842717,552908704654940445649491368874035352530145187706319623623457301501914745928438539515946604780201750298683604214062568,1604408734238964923575778960157139717014373053010910702,1005714022240188230354846393792834806286808620063206849887586738839717101072738470137320924502968535981553,1829377677925360341523137549183165167643015830275918042742272051535815277384247651752233508349,1785880959835513472111780739661969804631551]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12941081915209933010747608471062482013515303366348513199507789790983270066946812766828998446638088808687468714460288819481814839370976228493662866144211908976929429910665198064589933877065982198907306935399323551305761132284960591708712361900187894299286726450733921960554566222531958904813665690747372717823348233637426532653548290153065051597685182333869282264678528523960536516067587087214504656705148678057629260611210924711396721871437475556767384667047015738580549860039817948899558200586310713691457041998884419242394887851580222438961320827110007392038129285318319746530453857897126845255683033159992100259020722153359091096689453684293926433368590142948146723528646821542329954401819035926684844269705784002171565763989871925460707791252463744572868814923465290567260477382783707755064007618849981987616069497520212187463153695299287292225639483334278376004551928507308736143863382604359304713922324971787185509165829241023837447432976345773333534180257027133826831845381615165144831279125537775199430216400458017134304964296517920883104038650741382546796431672956677963361293742129060727576625337739865989607794383407663925636185829304604988800118077521330349068528856463483142841142935952253677914663573896241508186844209319805151154485910059053048666759565908153728850498570237542084084102393952678410844861882249457776352662717425292142054529619103178702108147274184766043451835489464036987049329595526821598262676964834655150403950638824999015526748941995668494904979289149826753153864564095297249885157483661546330644272535672326943091298300820519874857203595669756157527056082533214289305134245683895146160688759786490360791353342499911489414731424047613536563886459950681560620470083194514102162744200034706898487786919055787216272085284489651029606822029796160664573599209155093512402875560472150079305205727117389997524978747814896749390852018108633705304945612134934278896587125337204670830754941224073242874849009816337571136081235253683369511323610163286145160850209530515488561910674397022629532784200847953424034143642641195127284691483595975183982546497635429073616449640426952484745389771165406165691102398499317428041379012084402227601073228074963187104434489510497284037015977959843625722919402129581385525601609306571678749265629087254176005034023630565151646745082903252030321070628520488877420837343918408757522018729037904180347467447232742235354814620856886499994010844031893097812039291632297021987030629182283340709681201356862027745279049885786416707761518793667357687364540276130624742015215679599500350949562677775933004686659119092373085813163306214726816850135539098075670130399556917471228330428230179199266022090033959837197216345380341597211367426237081169924936055413930240440072349878134337309462615059532950773637700846897637502551797035104603834803022131803348726039003417136060179278837288037070253712521884961202035316892379656516793871734819480661281073435376482941260506877505231310412069957154893069704626993978300144035734006797534066942049842346144268049133855035701285441285799788551989862862352484293767934842229423044630750181221098357553913867634569856242629203546337089970192981004106684922308011215262218314469666878397008934954264727549946096258857808592303099701589905525274791239284422869993504089710718074413513767805061819386084209062578144)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8378052045181868441001136778070178808057404841369243178441332958839532523501553501900950028262942,1005714842826397997845824823092720861992921028491086714549141723237241760241942920549655837829109160976096,7185003521376989461186718621927837405915550665658286826965435458625249,1005714842826397997845824823092720861992921028491086714549141723237249735934436183703319987454626863619908,2836665594076476919560613180213664640540485,542829093806449887855222598,1005714842826397997845824823098148837139666146985579966280214680571036621192664029601932634513681875574674,8238815992433852398352997436576186654814671644056650306133917637070953112070018629033736796250868456450269154,26044990922260874532054832835239908,4529336991393942975259812629397605374142998329037843769840003801334978032904742307456839696677909008300151354165079154687]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 367826449896845264836501170376082593235021313319417342789290085559335296652538037276434936970032029791700305247942515079566214622372792270439510214372846097633720441591287907869170477756392789590425319538443443976217847056206481960044135716963880195551049454362506912112149596228969096941935238170168828374570554677214940530068181837098231725349052333627357766194817649850684612932645551661023367214577786100383342803262871969531904058686206501214000147611319920280030135282072741483507622632412942123248263605010356240594856781951128375782657061287708348636665429378160285004028133871043773776267754410319982641713897028853996964216285809577680715748930402957686826436191102559953998473957512430262333099018369429506978779300126704947620914541291769935568544217009460453090031904569476175613685176691219575031604910365068589836991068827532329965289613812147995317258166088143024156835464040800785933965939753974248777698305927789487724514468278486886364425470717517771490232361334475510384127984405765329029011350313454146084655888891401507725758820000218557579315010519471011160769681399125271088580538406853720412573539434820695287499697572595936573769013995031984941794667115940298845651146581840069147380377372594309805509522803275649316910152299497745894122896451432443992228262117892783753122553223435152494879792915778010567726933485186058339840658264227041556626637389060317411206494659361826592701305854084324625642919825921800696409886806819977207060805603458987855171393151275812721409485757055240278895818500260421227566741707525106343830975318262778482096630908130007292841037723912483998833667252651103513524385917259312078047812033454256893503467148624372061271272067171425947473880095573908386091058019739186544868361445964365388979146681423790674795017066041513469069816505957912622800499498079218387150613418616789247174189180151327112186824078091700491610256403002443232087439795694513915760569478393504248049892328344592531506018899007559546381711421921921209477302201564443424031854149865595128655804895953337306195537239008939596797051818676108694723848476687800302578806915334347847899127293120591269866406187703844902317725286133019974812600639410008344346061296506534080852337707554978838315386827936240026664304254237011866414093433444347383218196697458314573453402590794010725241031964063215433205026655361387058152776655399894384560572111834596904662601607205606193562669690585848642965225396377189069633715531076366557818573677109644632110179942268172529181826942272604299030420819312972127307839074969239602523020418729434477940125126984520614757172900750874767006025405121312080890434836411347430305422430394879547379930730613096919095611784790472861199283462587219800562903306379697495401546945203118785562844379782932986064959417)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [122767925149706786846414162975185652098745242735728358709612026762358613033480641349366127151470977189,2955969862095664091247116210013092029372984764791171775299502740242727023214617639227437963370022789404826462467950006759937460510932,656357158089305562498370069432963964290131381856905854751566103252952656521568642708571189989524293654342578452144466,67492380610018119014193985785060487631746686841971762244746338838379725556437353308863271843601369860156929712565,2836665594076476906262281590506753528046006,27259851663192957284378053918983193269216954538071170540378666863431416693098278920636,126335220256240532708537161974451544652010898923166775600920342113015241958671130510336445,14986318988001316775948371979199212648806896241888077861788555892772979372565393700933536736977349,30506001937267399876005604162707910,30506011840787714159045607016866247,2559070961079120782859506240529009671348680,14986318988001316753712666378806842297210112638638715662718212279598283443551925977228451806028233,68633002354129866268681312485950904795604452655197048752973184110191654702769258973940820388176044490,26611551472500956390102677898502604,362781410289550049387814542241508428810432120335612509723837382577808845414861,1782773906576925186282236256718,1069691426925276478632840241615,29858083935000943489444691662250448,244597424051106590845695200223278047697,29858083935002714665163317998559698,33184131783868959159153752777826771,28559851265248772581945684221501908,25962742157029449907472015451136469,204715716399246984997026656185748169174,289791906470745566143690815281185595863,3723877189607818858133502337496,244597423595527730688898475362010702297,30994037522090575153813840025559514,3723877189607710745351482024411,25962742176372263093370275501613532,28559851261624356414445013590614493,289791419692917496797961727574533382622,28559851264042208053661078337364447,2341300879505531342716954443364465496203745,8010864085249055004787945018404041049281906883012779534397144259704789965098009594199911981752803,137809479119293655674603004741921970246421276624205471625457626693343958105046645215608099843300499940,101247788698507840752970481913238579829062753855411125547180517,29858083932583091850206636682813929,5516497791230301218431796683242,227291290716154998879584251043537824176377904954515527028373328569852553940584197603303915,121319087723320984968784310167092935301088325771756,82522796214167411936902616098169606074131374377733831932411650642868500643757678323840586564116343938250071712237,194385427414638031679541371719454257294722452234734,23238318483541280446175275881047904752504316402,6752622167030055562046729753081228863627654812496953104165487449692545501208262647059775629778554499784352245,122767457792519856459890037905795403760940266154037867080761991411236594999159395550719684803507102207]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 104979678003383340897664464457486785882220253993366093784232814180351204969829311457933939266668163074827170801092289790683864290383353018319588617702156159232079468302000622544032034594655780672896935009473738613096680080756031109062448687139521307144656147392077233614265257511211130936203933512252906738004902158962141856722417561854871701401210567696027146798300996268408782448715217023586555458684030373545396743562728334923749846779488115419126445444601712587545136254869607337885155008019955238334957345917937016862033717233450431691037184394487312435699398479237442901928242145066733902422203200984272677458981962663863920756530108655382064989382995335478897238105673551959529488756988587087451933271286382376519616187019826442800290641339080777561868355885580666131787891132280505571131334154508374687415207732548141038537714546051906221501012635413145123831678084183409331625075423671766141632760780599554316348049433619683956868555552761170483216288517831669815117708591630609671478313766941912581579554223248754486616590115492582667784535335924276958096591790536057469485803430906114849772646156136514750738609439576790473566903496733485814976214781949174305067175165486353746812128773295490039935923632532153838422785517305289725243275487629523094055610314601961637519752128928279637570880334147763509910039770455159346118309275487992747428991805875913169149827027241290343090202382254144623032499941041564863055406506803796949368466956174256827610893282254261547500331424517500048807380120907139625620501119892587479857073145317083253785591451617388121538667593230174574117331181626653819659062413257994911695595094838627633009002759670434903636656532380719155779827899619153883868627846510340645186974865633984475674161862532885834152450802388957255075250305583957317650785851427332329371469361378894732498965064895504654223570380981805151589079336635338648916003090765078460539977082239375637037846287899153660644829056358484716905849579469681364583940511809475229651572687447243090341258259076208637103270161633716755713521552162628228959050321607376815141818405507559051673263000862348413433421981668653316281049947669816649511390445092074342410148373149838457543132562874319081547323224629729170145088482282768906527307900720293015944639878880728096452270523647061473334933772031007589654526624803366559442872702932869546616627791474415609447373642727183660323813760082908397135103925083532642742768264128710555059343144003046965049027358053267965657933591113105101726054121564073172585927250165506052003547596055525061430332743069040823997097483605633542534194196654123507250265372619440413204767986923603941718067748165842201514144769743482575562249682342808713143445749912281299617817946607732827230827302863012423460507194777927743925466792904224147410974435707353162539359651332167682122185183621600498963034674488726673154455041565041345246645058796468246279834162545952778782051081943630143310805)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2009098880077712182611919666799948358328843,14986318988001316753712668587608316082811276353558906275589201619757425475716933510706525921977011,36997412994932236667391085199467188,716786950499251477244650211094388119903722165375670953645001967965682643089803953126660804847025784988341,68633002354129866268681312485950904795604452655197048753731414898106031260728038663351598648582578870,2009173982757548244992445639031478280102583,49585381317571243001910847365827938947768326488156315652560574543952978844,1005714842826397997845824823092720861992927611312883107203731604279270975609078648211848606962345421415325,204715715824816203021845010916611597216,552897581957268429597145210444979414209664995655809241755072941450668617628897404691441884001952144390941916079956991]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1231423459219372807115862794062338208296039871552304093718493571505146286934708284205033895660191994081041902375317053891260497104466766941663537436325452611729650608994519993102933490791224827646202732352312018278448207221652676690390685370458922016086326821073911761464413192446840984340869964534337370068038953736873290507462665268988852558861060389378108204892328960545022880663183882421396539517172874313575894901745329767295855253645041234361576543162400834639026517239628468213067109502420200403854729649799556717210460370281558614528008422452065268152971897113988498168268089449273459071901934996335080170210085029298828920897966334694348705042387893209900175757477622342787811711784096768649643709391010459720913217610335464989501342095453504749614096286732800866348811488092260843172306031303653927613856161097833800546117193857282445826780492562252642655270892821985825754000840008387802689248639443347395899495258898153210141699643914418896689952960206853054477467860946451339921178278488200650021511549545890753934594602291686370848032648203456465439215933259654686647740144358136405809890231708093277221871385792651689680962730870754611121266480833606814270768749047691331739296566360088077671613940364560978302946644473044296667565722830966476433957993353695225858414369544511085110391248923355404399252274543844475487319587498569853619273066635785087596630588406809715228890189828159620712876514081778514306238864754843385366387852644439084602416688864545312484766509026840841940011532361975106708539982369970726963264445523072328470848457627874062431130649264529123554011096782663491554279026618370227026531258553017501553001810664620937812492893987421634239428358183203007971969636428869117314211988382337383023509157743763822807470161184027948140687086965727054762555123388967778106800994191783038927703691171873838451578587059562914436044734181478525679441828127620595911115862499654201568011958561168909099461803117736748679874737240667881735920134453675915829783185433607997860019091674422024103000194770016943215462487080912589037021183530929291232620226541524373703359180912529030869397629119115750342416738212587452525414679695878106178858004110160748498008447568336560797038097644046285613100428312340873349230124632338510970708505792219008345922489794075517568761188870690739529296988660790542428937280700061365240382079392690190473778843191396151796175139526873991302512570243409966577323306930561546606371554492634224316414544152281809961348745158970070110042021301550617305459732860628780079408528590893471446171154416872523821281572066347969935969417207592612825531018966781698768184401092377716418325958283466309830490199272971761253913561653413709513609390308555418695034041542088711090959716937809073115903970445)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5885166042102290026089329069154952032547043850203472962841,1829384642090004486537190720069194616358656327958827475765932765336089999477134973657801663780,64484274428398841035785728481757393309047166071681978357359918,42269779647145509667787327188378940,11182284807229193206602809089266681353527592176349654558013,1633822224197257095171752244839988239636505117098885027129404708642601655548820879284994417983,8010921125239663922318440681470751612777798885131818637051854304805008674007569913973870184998210,719027515827639058894472270481793167411985973528897981936449260160037096040532821596186914110317629908294,16821932846001202420004788067527736393645217945154145375997897908243713323085264049748719649793351,64484544246424336804995213660703046294954526235477779277981024,14318058505783374903153358821546968458891765164,1547539513634769975327450011969782728191293735460513198,719027515827639058894472418695667943343396972460661614591351061414271578670766688272560060855013311882724,1588430987077636723650616699801492384676484358415183785498546414481766471888855118361080332602222823156536117212597871943556003188889199386404351]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 74007623151868618714813745438700057262844170345849195649157859181171205365103619832021964402269806165606391679197359064691246132312624680328689823384824292180804353276191507381241097182377975712521811954963847985447041485764249556289438388731341161148948835597206412152039770749990033322758988539021677361946442898894456626264165778276173126324949299937996555349075214673934154603827318064904710857526152079607441103992758729952695119373354269835655519655298811976574859794699919997757403338698156793462976460062250182092520343734807054856090533131137733326363526224774303956882128044035043113381526237211560290927471996976589352468435303396863200676855496950151813863036769170203611093763926751448004897504408153019063607917552785173922120381077589728853650707880279206959231011880763332614394489814934471778131361049142660937876474912928135423199025271300190647660522571763796703653329758892711806268397135285024612056311337451845415639138243075823413101855206553622850843343911398066364967122178837635071390444904621031972912262292963400965588388786260986785259780454455697697768277548850401661887412881415893330174114768340029808357861976593002000030769077379987959745242509465617650065975940607218811292677686664811975539583639605926326863940635470882056128940581991657334374912592851562610011352302895265382843655084493890223271539039198931839507466812369945022630558635577576206873238449970142465861007816831998838399295242789680055215845499423959524589065955539558745150122863290090111588129623426769310981438352697606946562092077795518430663985329608070982525658655132992611761604974745759846275101658358991852615279212195995204769658401179311165936815779756176036270906676738142368158176427787187597078093004952694136383548571808310523208487440804703088191689133273652250334958967865544420744815558480535166069302415677943623761928215037284085514382246137772680843856526737048273483539831383432527438739969136382865161339532660118549336550641351294450974639832814242196065149616321104597884953313436537764454668648071220306877613126423196614805618719898391211127140021395005998091115547955105494542704788593106276268700768602390308710383777139474603850396756190751789737072375159016568960146269697826158176618827567913836543174430121238737314933523392271093033155397545952348979469495990615188264777943536711665657357877115609068233002038232499681491140824814543473478169353500890821881198826814269799521973204743313486064180448507170114429199126385217741898351633984623191133079122651954752000681383243064093846636975017173961803889408472506347953922792447266774661882031976819158228205425414945920774667237965132087298533437986773131173173316553223066073195237375167680474703091243161785229274800356309890469823442175185478856417638385983624811548889462206268280669996)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [87771913553178596056454152672811028240160763239826857249876051703890013776085087046664016904652433005,87771913553178596056454152673584199070654642863178215242049144182163916622406916854563346791184574106,87771913553178596056454152673805054953751940904376127429642008996642352109516369224328547566346151877,851172455549400289269798343148575983980217873974664704229461515768938567054555322245566300947670695520202,87771913553178596056454152672810960837001479065341412969210636490270763166606567381973612076717942771,217312649592364810175942887859455846314491538058783558909792665963530925849638377463124224965381706539578133943956300746197149695]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 22607068952912424480957702226258906072346581234865323614472559334032453037798798346930802265729799814906433059639100100935376120166339233416698071013343838200091281943213422666587309278574263992590046599336110973243081580179785953885321385645991114863569007918890958019270065386324596665803582035071738004285390810035715028266742370140446843773811923776009789582066549460844199298830360188045172977126529433996224848648601201977614087899765901655598647769768863029405764739015852390042974276880910167762438056589938122743462002495348287625314903740713388135196694620699010081813133098071337301301861261022527523815469670938747549642070076517126704138927231779496383858901603964855685838094137108892858222039685920246050051462026093554945765313639903901492768989170927328711046918259625946662401186257677359344345967602859691576255946880828148498042286172979838361018184544508393271121408172984549461074957868122676545393037787112814297631038692315110063983718882340927691298053830844980990599155987049513733094219359724555621737350390757471568655186232779427962225205087068569057580507356171389850732070283344534220680640927267929274239197786169013975068405327357053846811852545520058978370162834406909224767845301933587047027112595402797345408512501140978581102283717175223865439844775704692501264433650358839719519096619577163974805103549124085558378326189361977885658453420419216217527362724611765402251271738393073655546454387024782995066975212953646662676803206923977939099423667380592429198986954156942561779694552157342962312610447393852766886087665565417147107405221667620214067134803222929035588780961732122112812617018472590834042472209490358624588651981860382455381502666293613614576726560245492720827973482185461668384232904788599531548129886005693259117619004641182694105957960993974873312113827098463086403549076700999670815468202916290018819534343772246219013407875477220198293155889725244475901998233217676166972023440575352244635410728699123653577765260742651165335339720297290335909431452933749728819019050168498977418952719865883047594574830608361392692506884774101356462541884200990241450118059276327932613462151527519941408194362164746880765585931575888878637503375951324739743344924010354034980452488156409202297471148778948049483588673937010083063623281502585283448052455259276024229410650508293487631958223468621593908938741456727324105894253431345941164318822061251777863326592685372373530127472392457607061352374176861559103181038442258635263473557040185205451791494474176518218473474291082571068081245153891851091982669197529275487774341079890324502520405722234267010749954831589614746689237191662509078911870682394660526138259432128124928630590067383221708961824618596415001973819757398133434076873688313219255720)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [253903155390880393487528398829653043281,26936109645076196025618161952008293,36997412994932236667391087615387750,32453905637567647569104328710432872,121319355060043456867103959883122723962839407634537,38182514108393149854896455719785307734757151244191931198386192969558667237804131740347655428193266551525287766141,70000501414316624170927564841358376086446576284583257246891949582948224644931461197155902120882448511,4697654129345181984425890702789903551911084354894535839440582319949030159309957407482528427063468537367603328,573444107652876201337630838227384320866870201083371080638899888688054018071781259871768244908024427292802,4660951429247210675646539883402737573463730877664161981583943409656740994687803364664110148336607162697623683,4660951429247210675646539579845901775771187073484021954328002194575453834753801176871370555879799718789884036,4660951429247210675646540004804722854775118503649090818621083402976229981081076651022241744527487169250568325,1355839157786661300630164250172953373452425,1307903432148376048452468623836393807129480419180347795603080810301368386737720776874851936394,68633002354129866268681312485950904795604452655197048753731463898766867875866777389295068823205030027,16855266898241241554076818793042331001533616687073785227049498260510998521863405330196806953445520,69453588600580418491836382671979045118513586364352148395432100872276113755276346312989969612405844127,233962301564954213651295157563810949341,1340496007769727825832763754850943857706303913479002775613259057491038487533934164173786294741,289791906777763158809924283651164088790,206045106109543777319895989802288392664,3654487257295893940274334902747,3654492094032694470076228807137,4660951429247210675646538972569175013882247269577265054421130409498916562131143169479707616188916246358632953,159522937652552729441697834561919298042,55469200337396758742516305040843567799546581347170110369526132294945845269740869343343801207726781029114450127359]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2549952886099612323115348426675328194477293424474524827057887890736243429600261313481239389046525731917006687900590303510416003482437729484462731561427922981937470430530027301025909652807385357332136305737187443920877232549458486938854795487600112555745242978041518404494379019808455577080538325525985951544354591897663887415982852171741518345490945490318021565460222114399226417407573425570810879481003051442474035073658167962194642329607078507035855337102398618993431101260516900738654145538100449402515950097378948675913629212004840074864897795607661656091873245399173399836518698500142763735637096382991446970635934102669701652919357264071579830483551625848786298751836278836009145084015586384717911796174412421482679502094060762297888345540556929826018445860730112929399166665136271742847236489276161736654496459046125760310237095237624372208668457483703364588109664042961940387695048560732368266389650486550030040595135719859353418453195558401600902280728786915130182165976057125930729455170596348405449945602518852812641922124030293414179199477235259981448125243435983072347374124669114069805561878843651171045111928705470347668535085645454867143726893222351360476154034319229430931092068652345841738233468989030963309689871110105146737003528160538714662647160905665519149160652318625352861461730965849978271589295020231531011662149344337894386255519655826079054345459850797292447112179984760027810480492513158300517901655731001998115373207789852500275235151905758211607281725810222334428989766053831525871970995325996927725363802980335797311518355283178561384467808708359696856964894968236200636102851958754240571516283398512409576767090210594847091302254499472590598657104703551459528023047520068762683605398929865168895227994222274254293864137853409034594363177004794941785160751149204186822308445050407151466315741978900919275584809408335969326032120760650972733615342112360093234828837567953842816925119103701930076471605679573244171528985337760642519565311303378412941419646653021833247930344396974212145100982257124777146010714886885770516459631625075394674557439511886078896126234927129810982790345190039692000726897609770818201189132970463206874881992126500385281831318116328868228812482570911981736645327366696512021844657713102340525510401368639644613361926882674469394720093176904942523170885441383083218200425897592826857632473152879655501613848318377083145013704306836776515302428823885142330192491518124221224943974939656370908604427209764790795207894644568771730271424363806979891741814642198679136980176126783667462701855022219631524047716897217424522235935114283073959113985347549914493675866248188356272486332668517502791866924348903359995721229143793723054403186432864816517994914734729319094495345837109342836561928710987054071890987247040608265377885421032760998554264517773696385871209525102976445169629030355753484686805850884287011156656848503745438296875472401710339789371461481274525)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [69453588563907305533239117489381116302200232729073379046616904499210082050656073641843350157565995536,2009112175197613464140968588446907428940316,15421713101189439163600848395609901954700120046750054133477599293921449735460485179947,75641675627905797362791528757625803451141538196017,826535263452173661001229440647245319743189388712314751757142595160138409898492937602332184801068550564590,2814880214273617551934059797851010779917040,126334977385561060710600092946603303547724320360027360610996820971344631806498025844615921,826535263452173661001229440647245319743189388712314751757142595160138408275860544348609042184829103352802,360829554075434187060865684355904688565075890025700947085759773783443185727248658070059427643802210006174296646102574272218246143]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 120519961892184850905761802994057865212330743682865813873311450167556015630254762281595022818553994527014709356641995025382383146573006415121634799023011922303512006576759616209887075142023651283996014289075990968150728528367681642670876004354568242887080597471391486791242292983309131672489758674772439531003722814470346920666253883577426701909295181814266079287240520218403586227953011824252356955047436995394473659444936754043048898007775626784304349966508093094820055966404714685199407857625767237608531247383755370362975555413315906641006924052495872994683724940298038580090924514606830357403050013476928209335566110819670315115074020465326943232386871869277562858592569522004938079214300051226479852696724100911061334607739559098833766044803540693127518535958714553274742769910748165951718515597059851293211287062916496098849636798591730797137378992574866281333744144480703159126708672618609918008497906851505090291711146015985966322760282492929927447374858738736222940886844696550129487599811745734205848472211715232185946932980360877128071872264730811646218306508876136040291357319784957454139787697873951522302835154386318724817976217543438501143020702257076936640572751285281477130317818722219933615763520894451821293429113655944955174333572572403406790832954701724203904881957857267424336465350353613964146128340596620064831472190237596768593070768526109011995498312552135460353766095120289875694220538685728792303146572960913201226628323136196149482528764553775736967475884502302505433672890763034803537144410695048983309618407327797117720242609422153842709875828797077567523957795781157867310437488304350631910276353062061195961981779407315794173619568262332377206701435745592927103937623279702711140376476003775628401325701604401701708481147811276980059050181054252999803961604131998341037660218590447199158038801755451004626674544502209894294999080949615030021405605928377941330513435653039362937083720561700194319883377899375162074635607554851765097611265590311631920907704897707438598001851486931098561186545561469913405201837736766623104429078818533197392903683637913906581966257220927059320175359938844848507362067923522054457840560629545172129287910154972723218562165134123179582957371739027575787168944041736630490862101320653740642427489557912587224635370105228806600338233117317518152163057648060247288967717368067762614978058516042136394834439252875130680673407651003954695955403123882793541602605928417808186593444798788053039655030685925407666767029045902339874089365502982858057520559596491557303968480909995651024860553758462804415251070175099652093311262836394178487699514800988254951779796978162044594759429203105325371419206189364733580712090593849920640734273053726210644352026180246159600473193014617930758619363436769004974970018104281687716088782577358813873189651261292)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [100895417901876667602689140704009438445213548426796234345354320698259083041486882117130995381240441943,568963797515528646928294850473010104747624306516029634820975550352995203047691201543306244563780071697503,5084272384489660896183053699853675088181074747286039227080865595770274697316083410294568901680561542302075157782504516712,244597423605431250413191978370270145657,312791155575963403940298542694881521224813358894534324026937491898227054610334177177049816932611247367027247441620094,271179956003212031039557772901016677503,265862476172013705378626751389585910913,537599988419540649791187945260828441243389256495742156228704459198082682153370501024765307684865488039042,38182514108393149854814956872293570790134184390979481078093045605381793093265992141727930242449502292976347491459,38182514108393149854814956872293570790134184390979481078093045605381703868507126536295302437920436823897158036612,4660951429247210675636591415074898778092551805539487436290654981125707162046621886253234841388790224865307781,38182514108393149854814956872293570790134073909086774508182097075343208096072038899194218746306476498145895361671,38182514108393149854814956872293570790134073909086774508182097075343208096070709671198433830433572691085615017096,126334673724972837184221611953871914080562256179514983961012458547067356864273004296776841,126335341635990114384110611240290778770094632739447902864842581796395560420153641092099210,138898966006800578257352209343111260564273431647196000789105216581469922536190379026476664273766558859,126335341635978353697260670231452391497968836756452506293246383784283062853034903748062348,126335341635978350163566540674683732331373835270615474638278590033045146609822501162822797,126335341635988305132689318228070134833659204975800675890658544018159903322922413839199374,126335341658224909394119752020451069987543470034924038293221294923994775593557151684078736,126335341673046298252746973426601727663957124251586432528954285167815876422337722006482065,38182514108393149854814956872293570790134073909086774508182097074246903445777390625355491673908198082726743616658,4660951429247210675636591415074898778092538318982126959130609741153848580350715124466096526838563912038853779,568963797515528646928294850473010104747624306516029634820975550353000519959674341206797859792021193075860,38182514108393149854814956872293570790134184390979485497221767042404463029265017650929440935896548871342273965205,568963797515528646928294850473010104747625952824644462437824094375695345745393849893054321902029683928214,38182514108393149854814956872293570790134184390979485497221767042404463078269001800962582169714305646993957039255,38182514108393149854814956872293570790134184390979485497221767042404463067381295206358697840152540320448649473176,57094481258954626388870586212645752742686189037657245720659766999615909017,57536193025149222471266410587831482371643060011876150460190168549939063962,59192612148378957780250751994777968480231326165197043233429174363650895003,57977904791343818553662234963017212000599930986095055199720570100262218908,58419616557538414636058053857170252075592063077456464578653900105689705629,58861328323733010718453878232355981704548934051675369318184301656012860574,57094481258954626388870580731613063188721450154799750360062695454720240799,407406731398600495180563736955654232482497202637004539017931936,4660951429247210675636591415074898778092551805539487436290654981125690828493253109747194008961421326350920865,124842703637736575930027919078796905803688502176336234938769575470940131561435391561149604,38182514108393149854814956872293570790134184390979483488671817355554639687736239956023657410000569178868972367013,124842703637736575930027919078796905803688502176336234938769575470940131561435391561149606,38182514108393149854814956872293570790134184390979481078093045605381659267021382016462806777448608639711487044775,137805273874444834649824199320437467331379413072560950087509161837995555793732382779026987953875430568,126335341635978350163566540674683732331373835270615474638278590033045146609822501162822825,568963797515528646928294850473010104747624306516569079244979093192060951238113284604872806602859945766058,69453588563907305533239117489381116302200232729007523781857366985784833450238367898644060651019938987,4660951429247210675636591415074898778092538318980319153830822031472470633915224733141142836459821279280737453,58750900382184361697854929446469274625202585020287058757757448632806780078,4660951429247210675636591415074898778092551805539487436290654981125674494274783478268284420974573244976835759,4660951429247210675636591415074898778092551805539487436290654981125696273011042715124194816273444445637160112,4660951429247210675636591415074898778092538318982126959130609741153848574369189143433975098771432140777303217,4660951429247210675636591415074898778092551805539487436290654981125669048427928176008158543630835102764870834,568963797515528646928294850473010104747625952824644462437824094375690692636072593579842832918969306950835,4660951429247210675636591415074898778092538318983733897174868731429385097925428980593408725392415622942534836,573444107586081785208238611182217068294503418476799340007666045399723785618756819126506109296493237218485,4660951429247210675636591415074898778092538318983733897174868731429401431478797757099449557819784521456921782,568963797515528646928294850473010104747624306516372919815748259418191083467714777307812570261991830170807,4660951429247210675636591415074898778092538318982126959130609741153826801614618186511976934411784748733148344,137805340644411558911318364387476667720801215754152567037497346703113515667856672089309859177985846457,126335341635988305132069209835241707624273489855695682878642305043886128152162521686584506,69453588563907305533239117489381116302200232729007523781857366984455605454453452025740253590739594429,568963797515528646928294850473010104747625952824644462437824094375692021864068378495715736726029587295422,568963797515528646928294850473010104747624306516372919815748259418194406699963516426708193171220541320383,57977904791343818553662234963329471434040196325215293981481117335968394432,4660951429247210675636591415074898778092538318983733897174868731429363317860104046854373260061829399356484801,119368080426014712028653984406877689585011119684806454971371765794777834673714036849355970,4660951429247210675636591415074898778092538318979314768453431708759416431792695368990222794383523807267761347,568963797515528646928294850473010104747624306516029634820975550352999190893977458081727828076998267350212,9395308190877847691914636050042936787326827982150380625883746942331573703763589756305507678468816530634288325,568963797515528646928294850473010104747624306516569079244979093192064275119438756002211391778860042398918,69453588563907305533239117489381116302200232729007523781857366990437780512217851896769652133386628295,568963797515528646928294850473010104747624306516569109177264268642766970133741281151426865921196925496520,264590533068886622375703817367221991460305770875058746566508113512335814170971983728192713,481287375930854291028827588015806401364975179304033978441193042470759712271562,38182514108393149854814956872293570790134073909086774508182094082187854842381533190051896427485948435735767002315,568963797515528646928294850473010104747624306516569079244979093192064274308102746894555066120510646627532,568963797515528646928294850473010104747624306516372919815748259418189753752941161904299576280197518961869,4660951429247210675636591415074898778092551805539487436290654981125690823176097698067325107792405258869779663,568963797515528646928294850473010104747624306516152240457863928299856834837480908261173002804145967705296,1778723007828216433952063089672718832262374606873719718633656546369517825812442321,90778915734770245344830396052863401428474652095931367797410294546874900300885830890133082940977032402,2429030610806204982575727963475329957315476937257400298546125521983829510493442261912998652353418266025763494178418706801378923228371,4605882820894981033763121658961181180605301822285331902761947048176522123764500017886269582889864599217220820,4660951429247210675636591415074898778092551805539487436290654981125674488957871495127412003539730374680751317,568963797515528646928294850473010104747624306516029634820975907213924357448558646307819037728017265831126,4660951429247210675636591415074898778092551805539487436290654981125674489622485493017452088352404646471511255,607239394035258462134377343203739329217772791349402037930208373977,2009098880077761702631933017050561378364638,2971905313092317553564466500217077870501161744068241937520128770635093213890850015,3046560694211225933543327825797132625974742913300184025711496688581270667695801229578465804917121874524000519816403332321,2249014052546997604836125391382045850438598196732923532939717938559620975920463853459498708194,568963797515528646928294850473010104747624306516569121151712648016066431043342151848256332660616730881251,100895317732661606880122666362578355655722997404790792873317110553617921620594716012186446240485059816,7358112523893965364035798555627713600705713874897356328430060180758759646497280417390563065738896558107241741,7358112523893965364035798555627713600705713874897356328430060180758759634534228455326320209604633015584140613,10705577382286269970087613675647413647857167738,7358112523893965364035798555627713600705713874897356328430062007725118183935921356440886859865256860435197337,82045696268738196568228523424518256547788898787431984837815124753381469054902554642471856477021809239082169635065036169922169168177265105045201971424767]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 463518174225208475968533271548279967770977658506825865621267378501452819566944879500285591302153251298743721152860435862946294722879798917632332279181629583199849871522380289874047900651203615174628995331763811188675577683408919173795921475072442559881965209033951880012262131239696977147158104544635592793972697969316622712744484638220547626504764001670256047393357440259988537723385007490643782439242329814659764734370748348916014413307859267049286344635227281944911613426848141409926286749158196900419617935913341740817258041354457738198335393067200599575112815074656336261424415911155998191352808892306217468405637751334853860443149995577383494105046642200928080809093114087399614237527034046854135311703600750117322529654582090223816082057418302814931970910669532755588652181845605674137077056866589779493957905565697513057303136926655002999041697873111202917151864834339093083098313178469331708928790661743498010448768712627802160603318299021174858993901309646954861140604486345803723799516283325770789625283799757916246342267327214716903167883223032810784700903988264678739888870929166257951267902743184722050526329972646622573150192204267315993305003987782407034769067581681904356091082965417709152162585934150146793080694879899708464099004872263961159794294981947755828263831319673155310185938890708563867310378921285656697531356859235850775800482126971565736397307430366250308030654251127467966625909523779902675655686262813410956865162420529601167125037355795472242522801021489244001140093561980720639572894343947162634365625356912184145494075076843049233155861369313949934721688623411731448997985568066001490377097179063706487813597217839553103171925492773337350468099470076208229197467745241104106731137613476128938732706006150889200255047923180964413844602498014671913788509745093174239503646635628632337234074024732474182336682423462637464187911820675606905379377257239174769231151174552555121514546999948232878029470783917705732555457351813165322865674325152127678024451757651093746535185498124487918548303699255001646125575840048680717458501966240531138254997371795146086835650403510855405868109722001504013284467482742187591431219153839418382889556072880523771482012380706471215885713323806974641137283408615746332787470978536670176340748884375716702948119496483846919867535047823755947353087885985780872850353367956246881373019027810844285879393278308807127871774222197461563063011383565337912222924803322710866618725026713151601471522022477883380675465171660625616011521924763256853229849180685298900447777581446950802598236951798941805648187571928510963021768109895337442107300645215832784104225297668512237999142893964906892971134013574907898695851352959753373882360230470622918605277505818975871863695979906909880062472079911176153840019531891981652513281336522152207429141226840828489698011337119761352426996889473132575946618935878113931820794990397106531960623735880876331585180851601813941775060891934611499470576671357051547563989147773050169060234989337490391624473854221548124076216894104990342640269264390644615580069908100741572920479959206281414848429169262133202933183002053883637196143469567727878712624398984870924107771082109958111985523404298565717720)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [568963797515528646928294850473010104747624306516569079244979093192060951887190016883315768869631331250039,568963797515528646928294850473010104747624306516569079244979093192061615852111175853883438891760911232889,38182514108393149854814956872293570790134073909086774508182097077900969787652375514723255453334938258936130809732,1101609792847020088115727756833366619190928446237716357,36997412993724048609442018233659271,107067740045937040942628783519070908589411129642474086894514060,8378052045181868441001136778070178808057184162011358490402171220059749078281991098005499374841741,5110366406682664234903524749198,271182714410918124272408408377535508367,137805273874441849738952687198564308694004090252675293371742613969348806182768921898635961461668687762,12359349206360820404413345754521984799793333988055610830761,249905167870094539784328003284150300612,2429030610806144445086693630172310544512546293781584976853391411691047762877168259032107264098166113847069205764182648056804397920197,4660951429247210675653999003373929279962522829378738139001664106051811204045943426457472763812377775715758023,568963797515528646930419777972702281763369848095899130148129948316497808526761442590933754087902564954056,38182514108393149854957559835639228661452987018273914647407908515709141300318666113619476771289405577803195330505,4660951429247210675638084477587263919656553563661710998924012788177213329675997960338766616723376157094948810,4337685633254680253009301463524307418467016195504450887766457911740990201553262460532716400303365366930715986945946791883,4660951429247210675653503197862424692779810421755473865026871803511433014175803158182377307923462937005633484,38182514108393149854957575252841778917026650832157383527702626137917010879111585066187213637339097740933502971854,35534320707622340632652197590292563951178409681315153039612903489973599163205558574737752358118348014134846891336124659249103,5538028350021641643094157190891822422494258218051596617557275051332423073908602899288598815152704505877713343310559555536,4660951429247210675646539154827779766453100596058607320966260870235896167792156156503986247318510287827611601,568963797515528646930419800216544101557925150070475091015786149451233466684381398997449771795657936449490,568963797515528646930359277082815514187944792590223953020586241650990005690311588245299842252914890485715,568963797515528646930420029949859835350830068426242070823152412072520631523368133163381740832153898430420,204451227295566748447432301320430706147320256039935787390087415072912566073064381108965002282314148338086132992914331064120487894,8478221260242591007505332844889384869439285901177160096005732694245207080662897901950041166295004,4660951429247210675636591415074898778092538318980319153830822396758655205781506857757172677109396523653902302,299836184763583539072085984,2297891170954205177217217212385,14552446620335235398135624271887517096912110654721064622244853013933593838606521107512981394141155,4660951429247210675653998942665521874559039799369376795528228456783159751004271941211293912499930579637219300,8478221260242591007475478209152968298608426846810715215651477600000953415667658446450091052085221,87695807845924646050999699215651124097720055345128,68633002354129866268681312485950904795604251787941516379946972152844488615402723387977375799746605033,568963797515528646929995011842324528486420325317413567664955707996413069169170372436759009361750046912490,40891804031323239213012503956860907,4991675295168767875983320199148,37971137020589300609477045115301869,69453588563907305533253955160287005518728675773344143188640419629177137459330122661062298577678741486,171958756401426326547557886072511731352124477078260984428315021755572358491503060466738021589431129725139985059771302528394833916,48152082754111326680268960717569724561163567860067388819473108096456077311]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 233944214024141500501864158575612308652063834998070462437675699896658293151169892633614054582518750956786651646839918011704548765456235461543559343172739126887919671075829709286330354137463892056451325419695589970497976855777683904245204309968191451337914174085922933444681749001264534570352931166569682513983989379260568936360647900414655035567824263215616393843807121304787351206177798028533751329062018459282245657545267498584460605229417971490560163913609447895747201234212260108683227410861506017252457574213461718507888658405296616179342577111986409697200778781171917177146279133413327999781897588531663898551757922643721924527949519689533796800322807529897202538949019786385587631275430082051954562385120042092652186462127527506297655566318583888298254561199552534631603406274187247984772703607859612973902405189450980176556698429264248942064636801735078443748085543884649524720921152607339973622099800644417181541382973945311181101340967026650974932332269676936068262637944236987882801512517434944897592839141196633649399445941527574122206558664725904878859573338132375500432872412445305053378774313847326743462924233489505987388117781067751442888482702548207679798636481948263091155057274315168828480809746683760079698495104429233472536774790572801737043987466894926618120037783767985299616746432493075428204619842399504902218776416133429534459266115754689193248519112039466102946077614126304923302116921820998885178273197947512011033158843422486861433940315576174459323278026994579498061165608490171624090636954872233812347498827121928791501286260784985077888009727449676954254233743247325688549374519999647018621435117870318162374070449730208191971072854500394204961180782495669069379870734591798452400829322707030673193615035871191410154954778106454207026309994839353793185664578542807978184463787200697247396387913969238277620959832954280603143814810197250238736384716038090499801405204329101515741636542190283569126707692805217413985036814075634260004862078250322272224627753391056266590800875814339676107067763989968772545070749599698539219083174544061477689944522303489005684841485221982748971550718921313657307559100466915272948037921130433220772822863373260218113889239987394911318201953970001369141263325157388230767572859345191976689397074260198940802906476003948969366736064224655753594132270980076426466942674245004498941388844118967551710430028577065212202949994385069920449695291907788345898768029972202238609856377729021736470234796741140106528383527672808632792441923618865423088851270172597628594468203167450716481509443933166341591050077478268957048034928444310074891922475447603832811180838117340789133126696302691898887112979168613903872466890624344910607587281040352134880102234474961690377889531335007318606203337808341404186109074993382430409186039054559695462526077626279987936820339844661637418508472913240752355065422495902954666041246882457218294144221862900342621538739592903944351794348147433757879522554395083568824414344277959139276686847116504)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [204451227295566748447432301320430706126948901144384183130715434007648711510044269221344752402795005381983918405170708393421287507,8478221260242591007475478209152968299813728471692924878596538373565726944312508861480746208047307,69453588563907305533505918746467405559967955731564963584786790068314729932954236510746765025058336978,4660951429247210675637587154350854133014398171538728808153571355851376647434758706075232942490903396678217940,8478221260242591007481812576763055017243873044847270364723036561967759988269279585900178543063318,1547507725215742118025555009304405632958984061685412124,1556476960050412577033356497260769875979737293941485858,19899295297160973792190238211205462696096218676911766883927326454513695350115986536378670171575498772378146009537874717855889620513960228,4605882806950590126569541656275221790289009038345987185516134494487448771154218601015211226655066731661340966,33103031854803417739650354673103143,362043663321443049447442268412699661830401621523388965273723490554113047860579287235257592829853922893451627912605992,26936040320434881524086893888024874,33103021987555305858137285286703409,65625198871826443941375211189220842844455136672580366681200082529175449759235744241175959632649236794,5084341361147832033486399720098415014218167780910086496113917497515181404176059345692214506891345234771244070391852937531,3496051482825508956677266288957,30659588935306278821744983174462655358187460864484396935075124316277482481251648647492,206045106109536523764708138832599298376,61480111598117105783910681191388763417653547695232689719167848980508149926521843490061536844077521763024419008841,2248326416552882041053756666186,61329804872819580457325773829468450957413804020302371331834486622839039095892664105028992834862651769286947877202,100895317732661606880122666362578355655722997404790792873317110559600258937641990168507258067832910165,15700944334010116699048041209753629888561492310,1219714244558007406895545809183388351279447,5541654897787297807999240212762179269871373736128956324563558787453913867148919680714487613949314452764602714,467717990473356299377627842256552035746827914254561155462269275395750952546652,2003742099368593804466522975606169453113693,100895417901880646977811934682880966687912260568417395188588133570394192987466239726052490908063084894,8000292136371185387286828406608746501176010029313714146105887682524989022972529377809959377368896771824136544,274537848211303418559097332878275688313877403934705464382192809856282388555860957699617121,65538393181151383660991451136650354370692082524252079565329134034394034236762272886363274408252158272639927955810,8000292136370985138502210821288526491019542466466853875798518648199207006180572046295200233629207428235112803,5651749553597051733255991405967029703542112870041644610304987546202725715115219334307040685843368152580338020,29858083918074653849266580960489829,8000292136371185387286828406312297944128752075156287700303914521249862147568136558322332959376812444659855718,26936753379943024444913925890683239,568963797515528646928294850473010104747624306516029634820975550374778591604913304659256706759691713229160,379282492154405255568040604448210184858967970868274402489491275015344810006465184268588152066600342233061612895449449,379282492154405255568040604448210184858967970868274402486076482571567829337023978792763621092970558240180391775416682,536890516939992134950508207496957566323736234202108062032562183814853837762569061058017525710723408901979707778642283,536890516939992134950508207496957505578271740966980472356813037905794729347963414969469849196162620633529128658776428,65538393181150289601703723058914883616779154200874371920125922341404872424780435391744966435687384630556245471597,75909557226680631195310655238390165228743856075526954742300748051227696702933302660298135243063254581719104336239,65538393181152750826205852480018003893565343100273978237951915967312126299210460279298175277532901977029687226736,28559851264042208053658880926200177,4991675296792387599244421017970,165507709680848610706403657425284247923,41650924240900434241286846397679369523223208625662465360875730099040341756421275790044910714987057009376565717193904961466740,45284896247278507210200138583410150385557904916501254335372710913608862254885416538595983736061431805711527916379541554180469,163834791594006301994603063955583103854036472913558880988716668016621604816709374865918263356975141043725761809630293954236887414,612638634359,58860425058551217853592630117376326954706889361457262167926129127101411704,13312446803587244128636469227221038951571524621519180673739436709040929800708741767165579544931979003121835650314692678559838441303265282021772079481,4605882820894981033763121658961181180605167011032057638012542609897697608487119751591666170936705022347555198,3349164406207786954850497564931032704810465795285094835424666025942952050767900753756083965812772845053702428382820675970,233962301564917945138746883744417689988,8010864083259762029504213138833511176915367084782733438642941065024020752253195664561872048337286,69453588600580418491836404382995777115300228283911837157968967355814612025095118464695107465435525511,561516770812729723291963171573619678579643638858455289901230859774429441084504109083008990301300037750077870718431624,561516770812729723291963171573619678564822251436078816887013773693317388879285551045806998104249466997064990124519817,69453588563907305533239117489381116321947894551149502359459465984840169653173617575270466875165880714,69453588563907305533239121108104868714255584234186545811195279619735362662696380274636034831586275723,69453588563907305533505918746467405559969161033189853833422478643575295808643559741757797977982873996,4892646137836059539611004154253,568963797815954791269488276137470647462875823172577585063238328096835298833177682406060462424754055393680,568963797815954791269366859331706539395943356803401115131573177669394540113099444130451780906928729862545,568963797515528646929873402342240446012601744328894290532986882978047758094271230460843302031811246403986,568963797515544944711171690226661845287797707225126790102121650990944633394825755112485321578261002695060,36672854840489112159487731209384341,568963797515528646930723497855521754511542108913651795078146836457008396182710869878319736627648031469974,568963797515536796567266456053741732602272945072224371503972908352684219675880605924907369065816751452567,20716855828008612041172478342717435253640417414883515988613988541303249596550260068044345475608557281906321910385883508444298302564970904,20991059122414298308628842848112681444783838411841205549360410175905389614873243134629863157272751874938555084699886678028697,5648984399470725221654574253355122449816508125461120893784661849559416782037872972475098714066049448961608881269595287962,561516770812729723291963171573618949893525427946835047140808691253868840980484256957762201808422924131404734997311900,39593640672917149837963669644030365,502413761518138003106412739215481459370821962313715466184713936344559388481980111647516179805147372499666610077938078,38182514108393149854957559835639228661452987018270622633834376824402652940799774217080244297887327406759430173087,81320599337390448893121017749095760513064137728636604382422792927298592419882820211427540866745641099127236440481,35419928594659025400226,502413761518138003106412747358652132344668440965944397340758372149428401637751637017673337453740976582888101056197027,69453588563907305533565240483172528034325092161482028940080722795082050013701927351786561752900153764,7486548446389108942544650125734231760663053973976759427755948235183113742782543547446734299699653798434812325,312791155575956683611979224531097342082827807716830377663264714789078053846251425126123491246193332547103947898335654,8367251914929296423375057750539783093787060039125607676936659412708106562174084241879707332618093222672052648,371650791369746746083142354278891966245068672809562053730850193319597283066580201260558906122241889287764141973280452685756215722,5538028350021641643094156756917593507604694836029750078236476089177966067769187692403501150332748851913846634068748382636,561516770812749883182060382807902809704589451908307050434357279777669320936872622884374084577435244825867745094644142,10220398796649274184384748632845383830564993349729037650520877597502836879948855078053476426371244662567580079,68544527687100796300288473092482611507185649873989794095849807379476635046667761553418997949460970974702093840817,568963797515528646928416400673071149209408856889662008940920767910393538752322405681807856658180642812339,61329804872819580457325774824114938598374510707539881842562247935803545909146136187949143671752398807234292855220,502413761518158164363474936428394730584214684120112762135722114291773964030165401113433957717665145352458160750834101,568963797515528646930419792805849838203007786200931125255656205066673873574766850369848393041374383026615,502413761518138003106412739211005671719236956465953015400526908750667728177304257569355009834056810756776111972135352,75909557226679537136063670866245656049839913716605732345059634309646869902126926283404447758509446156396664041913,21261441371778198284545965802203867819311370276597608890857860470024800978436436478190548292973849888853445946504276818182414711050580410,4660951429247377561871355297095528742427752859607898460248448193093744513068332897203661636188700843027050939,4660951429247210675653999003373929279962522829378738016390046752795603775911441477732516500012098229003989436,20991059129802174433750109789761158917430967451865670148219384690990018712368690309563834910290383225317538490335922525155774,1408686131862060496849203059526077765904256527479330833014529388464477561710245382824777564120246299514740181005106183005242419950015,502413761518138003106412751433221529666856164253058088873829824306864936486406181504572133052357068913869023019643328,4337685633254680228371288546549908492271703349589953096845069596734509446874528350398009026801843840940023814306454942148,65624998586369708226463372224222221829822508709653939345901730812850027849560190729894159241621647813,50206850154233836423402525639921800808263135187013343852969139009017812801961496917989399040246424299069799248329,4660951429247210675653998942665526397908489363143745524763598300201000996555038246782851705428704401444418005,171958756310640409581395405609345196619885018450205538205546603311021793685889675031191286092161189672239593786946467695796793829,238301755055691098044316769829466648496407926505846592822571940810987897568024225947656324532506867059729048283354550965568123369,2906034043167865589190252771313591609616592189168044695667613143552444551943329510321168181463281303319722679542074068045807615062510,433098739426908343388238065560926520071520835395120267423391795545997214108128894697334846084821590676440017352840990959941928345043781279829134600299938434065130172922,568960789511728256395697478378045920708680647877679950596665286029453938686618147215200396456204370555387,148441938124455343760386363072100592112761036769047259005393712113507415473722966436729889243022154255137228070781989486274340371913517726137810340140818474633902124034223722303616041414144511]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 120778974723902927766251674790459332755305768049424742818800726270271667578635572372909098130403509202469220715055436610557511635942722478729175090272920964072550819004476996317101606265375572132656473141262589732755121861836917495295138064834249224004058769287216295585311362827393258191472432825665703778591168576458635362442812749580267318029102068711479257251338826023631959597543612696236447093348426574477064471814297293340015131347493502383918729140693773972914111835892063894981599296480449457660379201355038396145504889028439565044504251707392485371250838175904929629812271357366225282724490209345567879329348684859790701407442138829049539103682832328359990535297828133535423368340139660025859245659495716874305683692465933228003704584087168231373950095203344098931032803185901555229923003686875195347054226458605433750204703157523424426431524126293509845271096834243118626673642523435618659716908764357297836704581659830774309788142107971714080809082266500609752705610470856603549387551859262379571714270124435338549203823706594723744079797320545188384148735074058850603524543152107013145759623251761337775220400568584935811744736367479795252828813302450916007315230440873123434175321563526779262789902810500238839184180189671572523815876550024407348351761584445191433614144892281401692721713835090280585393965609732094195650473661577543265109880225096077600955290854025827826926975670837504087329956010454087957731560108961557734559768429497408749289372364943883200684355635223455686792073457628107781237687594771242383011517544966327099761638746668974094917721399568133317584562055600367587517789468261232962475975558466942381845454461345123135451349055576095493676578655494623048157780200223283437885819437326125026844314995170854409999840115139638887433444941330191001403807734458225728549460868153314659692436055996907196406519650091598305760292407637878412663104855821776827400542596752514770738247375485705181729755609427518905307748914160901006137862425240598301998496007309247901471471634353175933247492159327128250326917606837176894344033270674935576991593460837990579765607777305967242172414719138952580267821894796630781655687962744830162266310867177963537167484759040755585233814636363122899116939820970525375190445283706416182470960492638579989927200150597020574041458690355561284946664022371961082314557257865342824262022813281624244159857326304707978589901202395744514032983178809424410748045916609481543336211115997755255995039784162706327641110350322422677907288251667421293469483307631313741762765725854025605679240914084839548519478403107607559828211740383055352220867441940430855688944780853665615578945754271108890049441723681808023373418594562678149257051300285786960322887752126772753397656863218131032150604043952044064183720111218068077688510327785801627233804776586973380251478955386230650273673206935380087669511607553495589296476346216484057345749859652523973561161535745590759929656972655951354369396325534040700561051019220225400434037765888253386933551323380723769518522112425296522610003218176703735341234604052883241051610839764219102034936552053045694344740413085680494550660281823920803927737699967724273418818213705679713652047786838327658858823894479468089166940547561971314905717327897655404483468723869136856071083690694842798948831105519526259089578397568478429258042534885285955204)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8478176437493089681799672221810309897492464014165813170302457000230037250623419034700084427207222,28559851227770596326262297650574214,69453588563907305533305830016265323174276025069469955629985967286880653658128795872472157722381497335,9395308190877847691914636050042911457365393323818548045042383540279603423137903208006862401650304726983619576,32358860904664729297081322806401359469238679922999144824656726610332595514741121725438,61329547940494919344346806449486675182449554532675951064909034815240145144886141708586180632249604149248174175231]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 467560282819647958440255056018191264929323231598281003928309142588560452144587371071501265840601952985575365507976326971869989110969196404386820713297059338958732379676164570535674515800430068010258793082799723469060906402082369993738340430849942223810197031188222126790502726677870060713299746129580738485547559785786122783029248413458501472261369674484326521385400016470893075334662576313835973108946878769727028292245285652484162008413677475712155590066990836516574510544431654713900621629915909441293389747760535858324502895221552312053596275126198309606139993957880577705065850031338916807722206261305547333553637007300781461918051445635100217219048080829051555186027827067771079919360417256505220459128652409798001217729239602432041971712640286895743286370103977859349822332820002374858638645695180402939495866743503397642660883244966233674840837036530472604023220510966539211492984449846359944539697303803442842348182086786837883002773505856925829414953093503979251127149854838372833587288783317440808277999257059400349394478519160081296122357206933314999850646190925527112347082149252098405703937765240499825686279328190013632007850185446862623765614047942432823276785777773483683031599628434585549971501626102990850434440875480308889862161400118337233641286017401341065737722599255582151805929318356568651955047217767516148766656115425755490957274606751102998837299090929895415136082835902943664847823912311735866600022331069962999937464856938397198632470585688216338016310211609602505716341326676072246845748776369475484292193950264549646141847809565491169364243105000823593066330911927616668074152332518349125279653177729255883562490609144656279628766931771199941432369809734590228831162372077569922925804663997606464758720043370925810051255967675440522894086366975892131486512417962086949725673786527836590311101638688220601023726343052989797087847863441737155813956237920627534363548426242436306242003260855270986879362368230355974008214013034794761429812947291192925375301085053752897508426123383717557112890923266596930195852123635143582516475109251841349419308907887806055032666137427353273610604352658245067143483989558701770437372652334579872193317460182931913236189793485227502495060825542312618412634710907621998789374250588232053439093249761358289521365346848196176804213498332200774418836917254054200585617526310000535072587015987398393768466181211216725811804733676261133956966792253683530418117650696731816159422948795678422776021645573950421716987729408386637116536672287060020740265214576633591577151002720833649716780150581383173282294290345844875162992566817015528959805854814161768674426238522514292104270629271978362516361313086187399544114495374529217555009327951324442327535267130923327156587439477380861157017)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [10000222929514527745411464227015717756503356745711028840203091989195258895517295310959389137688842043335488512,312791155575956683611979236753313746517254167926558757632247959023489959194983803817958558951485420359522346430739467,568963797515528646928294850473010104747624306516372919815748259418189753590642260113496704188160164344954,27098388747082138912669814491395276,38182312244676565829574485993055039423609650904928199375522191149726839851010625190258585575010947044279660426446,4660951429247210675638084477550208640965754072459609193397092213317600165582166095205247642737366272770684203,30659588935306278390372669852196921441815176629649050922569155574358047386945884108076,159522937642649213702765804185961641270,1034939118681956910093215555194993662450850383482425673008208484486110049093443347419142141253,568963797515528646930966153594117418614987358829686124270228002561967954573607003232646894724969817814347,568963797782579990848859286008249610875470412643787767932252013891945611646589293736798955461820331177293,4398207114772415569515110148767333025051138821273749034246214937596317084157735319357840933484668401780060218169980204366,8018640125298805533238358630627186308498201410033812557326552540870876940284830361208521845170104369911280977,69453588596506346539167400548559484909834285829117687058473933426697612363311189083870525436985455954,38182514108393149854977932682018718515970191371683395710847743504526129619903737688509869751892262555175660664149,8385599903857216975096092098728922924642008437950325758117933335625462627774727436363554955250496535579964758,2429113195454220433616972437891291833019557943958955918448159967592003826918455387741536886178649751757360274816794775410251231507799,640320783205518680349389216584206017903335897218972586900743355212247907158450055041325151429860671138199626714297688,4660951429247210675636591718631741814336704563582928769843302672130247045242363745946426745604663919423632736,69453588596506346539167392404940480490050096889623006818011953030030759513553605926734705888646509922,100895317732661606880122666362578355655722997184111434988629114955998124768720638514045432895383909733,16821932846001202360711093212918386632197778926145802852129060077107147279340543680068861883954534,159517664156729932866353684734868731241,454392566466282231566447496111653340260615877536463783473827956281692593578913517985081908230095225411916361120200052,620637065435799263686282281422389473635649543576168061011328164557647795507195142400032135941142572572830123482527096,10705512008193115136182646999136076721564005756,69453588563907305533313240709976511410783133612510511656088576565899335783865735764530359951683597811,30493718497482369806372256654839919324810161322052284881341697957201671537393288006757548581166848051296315361212356874057215]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 72805759279587035435985604738506412467126681323466804491999404365170095009379063052701096461701866176825581349764882645559880210361598029001037333131376181357843253101631506745400395448304484973205057307057656379189620125518293650690778968883995549493359438133467459950497008251287660030279778452672246990138741476420490163199902638528453265142678341742732379454168247507890670737772803267162710206179196810458747305338555780720015926053225382475749940557615159004445922428037731165002187050805838274764313253927781731199276572395703739727557475516185986744445370372636482749942251110565228204400895440940809304866580053872586714835582912062537725385725811484337180605581447626948885774990407986908118208539251911251587910195722315768345195591931043542374952108211985310621357624619202896519351513885153992805329582129333594218743726993519342228174402039666705467608706512897963698379471669119743202109927022409427606783541789366025331781810320994674022420346099418523234850520313645841879163602779352183770346272677455341105709583350318346762304668080076034655871531094148815160396645224363107990162073507759463525782076718179377133488238130487200397559159727414922140381417466426065912453813755961181497124003398669868501019572438616536193797451088929293012003438259191727999794910080155122170746390967095152950625050088649969242556297851012494509893865027322197517076571983366429358037932190295955816276508489158606294051935917315329178477554011085179091983813495143677923690826035585423351565358376101684757410860116911509739225090189941831716400386268073228974644719518928491183342348887788721510848175389402818013053250110631054310648122792902874246097636379878861978625046525551303803646715547752364272003903578870886713401617508374920295378377019409545337105732697509558838147758066221519548936422322633130707858194171408736863424356108926853923424003081649274945362121159165110255510592540427338842776258067930640256087903263214314593802421536283202757614897816638148100669417784277478277619594997841583769031305656488169063992365451569155159716563769751006037852637820943490585011610052425278022336596518945475403397166053837786673366860523659724723969580847228701673252878730510923749069196412359092481310702869859320636216803475157070581130185098646047532551008928427033004018939711655170343928975385130262806583238159281501521755736101877808234272573586083342251051739655256247963324891144402854471599248189630826862401715246171182439511445634683292517678072909607769722153072271470471978866958040664649801188480222615110178821562610684652183375815888666229050550429080241565461047375333820929975166987591149519926570252837034523162470690870600982910831502571649745493829496135218765922106039861835316620891166195460235710488807227809950405065914078970431913418430088526653564165302830260756157146582801975763138510282990626146684351894286051600651277296205074762267851827146366225843200868092827720264066800352427742752432266462618)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1034939118681956910092221461078243200513723980322592314807436027158518652531869654126744942139,312791155575956683610644126697828931912778333463360176531029843560501600371311382712056277806906494485406413976876619,19899472830606045600329781508521036266829020204181562415898409370458511928035466181181451849595334994699675323505754608874387556920309332,8478221260242591007475478209152968298608426846810349795640654477210156211388042830398454056990383,20991059119949718750317745650963370886999901042539287842940327219133294819760049744229070454889045486052991327979310053177029,5094204152225527650320260200144013177880532588996494712416363195250969892961142289981414757368604986954544125795285186272,568963797815954788285123498618694630333389645510458950967064091566373027599048161826205423305775359571920,164843743848441241533259129092396464081,2108184914847608975831923911912339554006477373300084871803998235658366784990179381065678620496954575572994492940038539218922259101444462618873984702438357631073647923423264306098190335]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 758444043728640611730591802029880250126925953693420006326621671851135112508948308336021333556918499778982739259273259044290465961204018224988705978547151866852249713748960216549947281423788712063978843579566508758784050801613993790933499557163736566259423353038317432921961325074120289751890935697344148675013107316234759270935977955169906287366974307306297597316764002090129014728521469345547376554678615630991324885501132463550151139695844853491455161643515396641002084473977464827974773011496852559645656379502305354575542125234448536453158247247578728088553379940490316323524206087694776852404777280591750518195357294164927079669112613713451764502423506496641935295874706021958935452146243237981609875829631350291761234997075118207234267130946702249475029226487608207885896818248291286088080785420220246740719878915924176141250882778679735144440264307473364291260405455212208458788797195322204268458406110118547909053593401910953181693213635007564845963068524352998630648459888823983154456761015737691450023968545827622153395521835661182542827158127691249956013168796080852982669881078403011032333351375194871916317647851118983122971441428187328005895949801714839538370466084586740797187007571916483601182359481488113586846304977563629995898470251659448658221869865943382511740255340023080832964006706940310657014567546460942810178040347390798085335756752236862326149131368314732592825816051275444493598976445512935942248174112429663633036901716681755193223681465635683889559166678527084482235527560234966037471920927995059264088138376717466563143348036974305905390179716068212915313990622257444203790587780350126774452740515727185706177702460847067305753593892354553156842624242672705702367060755004557813708355265050801344293845129033081634795121529600346728721215618158426557080185782021368540845691285027736331519749575610354449131508322789272635972351469547694228142459218488829407101262952534887322263813410435605293484038927022943292804688820186117674514567321980088136080679751068082430292283384425185433456293576482891826208450692241045382183021180126210238344251145257865327534296389036469113999633896352366605827489448866280730601007615112437190138730168444036344621288490372704744158176514019062480591156857056926414193131532731583840763585232884918757455904585546871113475367658278391627078264832212865202584209608341202424264971787724807201475157929918025314502831514562458589269822219903484469763363276474741571128982396559841808019720872154894570262942107228877929589005545036484150165900441014772695127428822791766239468295348713846520006386812413700298822291382245406557755022217755157772354943319867056501242909451421206323055647148127023656532988258414836519468729087272402012595627877004866845056454918610224426473672948111558048961330812549355188845821771698483386909751793290141)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1034939118681956910092221461078243200513723980323528957008102659276896800683073176885402908961,69453588563907305533239122917356263047318727222325110118949806526183180340261160969800022720665205044,1034939118681956910092221461078243200660855526329702743969304000412010141126888063839389202742,7486548446389108942544650247084343090621888514103989482734649406226018787737565185230624447108222204439017789,568963797515528646930419800216544101557925150070646730516363129003369601551422233626015070577342499895614,568963797515528646928416400677594498658984151799161231464059003399826250907295918726444323809618521340224,8478221260242591007508046721980884467769525846138301218846043709510808031382572689075226630273346,676028851321001177135517182240917176221276225101287851347226085104732186006980919482848994115341876327148941113145667,568963797515528646928294887528288795695398506296744234600012533208130607447171412824831378790509908703668,38182514108393149854823113968138640214617705587594217711995527523789608782441181129403247232975888641380243847679]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 141282902292648459409452637764380274445561172724099099142888833781646359070705477195484349318952646924359358844946255771446024353417595914544233202485824420368088750967159481920442531003809854683805868047560917023778103683159695775479358800266339268109646480928030576347352025697042531607961397979382381079048510003934877175397870635303095553329778258520244777352275265117752868134768270618989736217289312402037501809317272249956834260329320509229492314418108532819776154529494647291691398646893731316647871607545760724133736635080411648742809189578520664224573973586404707047588027045466133425007554058099716070427349349843911364732174220959936802050794947391332327923229124518778628692149643372244833747529784906061390327926564015260670382527706442345681291229343456431165021097570251171095671898199624271972674532166341502700711144091373517626097670625145532553255267068140987876118568052020216063408810436468240331509914607330496143882250988818056422797052064975631717366592329753482490412471385395669605941463156971927459473065132648426097642093321196043888759423157068072512695772605542804009919918042051300094418104812430209310384516901826453993541068374100639447848754718165854865901455410379570346336834137336067199606761997401680654314279390054763270520189919515760335371243796974899883841906035811742527446278243789758789701483291597482348384480968433185696883853405165179957493382838077664241688410946130723370159584017050309642580658713342374402387356211768151227382378025436436431031312146966023005581193139049929462003641951206122621893591531454251946675481313569739898365339134751235550881817447152110581281601379883812205242797638155096459229842771513222395332368460042333916154260550733453333362737269978026385033635677222684832241292715829621409094227817436590265014840870418070716383360141306162648118066083088706973073840735188560009674864164501313847519828106344130811583725496876692823673596381231902496327585275445401537334101597123158659070078956047090310702172507006006651971167216147828078732068654112379984819421541392278530314537208231392722471030244960742572958698882983489869480752174843100201488726591688167065789785179791197237512304442592965032335018859502316804342561913508122873457816589641796875444117782215991532818084637493423300572608370255075069262310324750694615229577406370519731618052036893501185384358462547872425854497239848452612193448494652837561805797936252163071417821754606815704220437896756283296172295093403346692526881384519347041112440289456230646242493062688125676991296637207874356721047386123527836192408035961436097301028641359492256747189031560771873532749061638676711891583105929861306484319189777984850794018798251812660641484773653221801347679065413241210082950739984258723230990297714009095166515721522438034289466220052258967627290140309375312661722084990788)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [126335341635981068126491877573027734437710446816722694678641815855592289658611505110825543]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 72 s21 14848 (Replay.Compact.unpack 72 14848 148652141304759467128481709658408448453143839256324398711929151646716940020277167474379084095221063702040051567252549518591775828095210686992891417000210835228658758866053181270997675385356586146215552589727571157351628221802353789056667217856740688067583167651606968680828543621276682241937365308756899093535531666403741658248880092216283411592009774483351147995250170547407574538960788)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32568292187699478351564692955875900312283062058503886222606027046736972021768 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))) 14919
  rw [show get s22 14919 = 32568292187699478351564692955875900312283062058503886222606027046736972021768 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32568292187699478351564692955875900312283062058503886222606027046736972021768)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b9 : f 9 = false)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32568292187699478351564692955875900312283062058503886222606027046736972021768 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32568292187699478351564692955875900312283062058503886222606027046736972021768 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=18 ∨ z.val=24 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=77 ∨ z.val=97 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=145 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b12,b13,b20,b22,b38,b48,b49,b61,b63,b65,b72,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
  have b72 : total t p u 72 = true := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
  have b120 : total t p u 120 = false := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b8 b9 b12 b13 b20 b22 b38 b48 b49 b61 b63 b65 b72 b76 b77 b86 b112 b113 b120 b125 b127
