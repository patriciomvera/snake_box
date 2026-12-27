import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 8246941245443)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 22541129293831) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 22541129293829))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 653673445696395303623195672580))) (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 25840603766799) (leaf 668530540958600925356459376646)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4342031)) (.fork (leaf 18143082831881) (leaf 79716807745551))) (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))))) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29138736029701)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 683387633859443150674689409028) (leaf 4243733)) (.fork (leaf 4342037) (.fork (leaf 47830433718279) (leaf 84114854322197))))) (.fork (.fork (.fork (leaf 48932092846101) (leaf 84114854322185)) (.fork (leaf 84118612484121) (leaf 693273020434023940974270644232))) (.fork (.fork (leaf 35737953378329) (leaf 4276505)) (.fork (leaf 85214231765019) (.fork (leaf 85218258296859) (leaf 698225385127853240133640929290)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 51129505521691) (.fork (leaf 34636831121435) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 18143888220177) (leaf 35736342732825))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293657) (.fork (leaf 713101823203226734181090525200) (leaf 713101823203226734181224742928)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4227361)) (.fork (leaf 4292897) (leaf 4325665))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 723006552590849304252500951044))) (.fork (.fork (leaf 4374821) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56627600613383)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4210983) (leaf 4358439))) (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4292907) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95110776053773)) (.fork (leaf 95111044505637) (.fork (leaf 95111044505613) (leaf 95111849812005))))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61026184060943) (leaf 34637770743847)) (.fork (leaf 25841409253391) (leaf 61027123585067))) (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 757673105447744466510940487698) (leaf 4210995))))) (.fork (.fork (.fork (leaf 31339638579221) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 4243765) (leaf 34638307680295)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 35737953558569)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 772530199529286403885239795736) (.fork (leaf 4276537) (leaf 34638576115739))))) (.fork (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 32439015923739) (leaf 67623924949019))) (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 35738221977645) (leaf 68723839311917)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (leaf 35738356211759))) (.fork (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)) (.fork (leaf 4211007) (.fork (leaf 4358463) (leaf 35738356228129))))) (.fork (.fork (.fork (leaf 70922862583841) (leaf 70922862534689)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 46734412128261) (leaf 55530505150469))) (.fork (.fork (leaf 44535388905541) (leaf 48933972287557)) (.fork (leaf 51132995575877) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 4211019) (leaf 4292939)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 117103961743381)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507588)) (.fork (leaf 4243797) (leaf 4342101))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 4211031)) (.fork (leaf 48934106603593) (.fork (leaf 48934106505241) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 851768033450251791294591041560) (leaf 4276569)) (.fork (leaf 4342105) (leaf 51133398212635))) (.fork (.fork (leaf 67626206978075) (leaf 67626072629275)) (.fork (leaf 68725718605901) (.fork (leaf 68725718556749) (leaf 68725718556701)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 4366867)) (.fork (leaf 124801751228515) (leaf 124802288099427))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (.fork (leaf 57731139264581) (leaf 64328209031237)) (.fork (leaf 61029942616163) (.fork (leaf 57731273482279) (leaf 61029808365639)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 57731273269289) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (.fork (leaf 891386950410702958152473182248) (leaf 891386950410734484999266664520))))) (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4358505) (leaf 67627415068771))) (.fork (.fork (leaf 61030076801099) (leaf 61030076801067)) (.fork (leaf 67627146567755) (.fork (leaf 58830516477995) (leaf 68726792478765)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 62129856929839) (leaf 62129856897071)) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 906244044492249402425136169038) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4260207) (leaf 62129856913489)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (leaf 4391281))) (.fork (.fork (leaf 67627817787491) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 68727329415221) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138131064978430174593076) (leaf 4243829))) (.fork (.fork (leaf 4301323) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 70926889607261)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4325757) (leaf 69827243663423)) (.fork (leaf 4235779) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4505989)) (.fork (leaf 4571525) (leaf 78624276406403))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 85221614641283)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (leaf 114912857825423) (leaf 4456847)) (.fork (leaf 4489615) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 101716973527189) (leaf 119311307055253)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134704470073493) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (.fork (leaf 118209782161559) (leaf 101717107744919)) (.fork (leaf 119311441272983) (.fork (leaf 119307280506905) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (leaf 87421711769627))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4571547) (leaf 121506572230805)) (.fork (leaf 121508719730843) (.fork (leaf 87421577519247) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 94, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 100616656707719) (leaf 101717107876007)) (.fork (leaf 105015642808487) (.fork (leaf 97318121824393) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561))) (.fork (.fork (leaf 129204361732267) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 140203773124783) (.fork (leaf 4407727) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4506031) (leaf 4571567)) (.fork (leaf 97318524526761) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 132503030833297) (leaf 133602945179827)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107974323) (leaf 134702322327605)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4555189)))) (.fork (.fork (leaf 4571573) (leaf 105015642841239)) (.fork (leaf 100617327796375) (.fork (leaf 135801968418967) (leaf 105015642742935)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135801968320663) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 136905775063223)) (.fork (leaf 4407735) (.fork (leaf 101717107974313) (leaf 101717107974297))))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 103916399665325)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 140200551866551) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 119311307448517) (leaf 4473285)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4587973)) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 4407751) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (leaf 122609439662223))) (.fork (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)) (.fork (leaf 132507191877839) (leaf 140203773386959))) (.fork (.fork (leaf 4407759) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132506252353743)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 141303419248849) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4587987)) (.fork (leaf 134705007206549) (leaf 134705007206485))) (.fork (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 123709890961621) (leaf 136905641107669)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 135804653068375) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4407767)) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 141303956119769) (leaf 122610379350171)) (.fork (leaf 121510733439131) (.fork (leaf 138003542139035) (leaf 123709890978005))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (leaf 4440541))) (.fork (.fork (leaf 4489693) (leaf 4538845)) (.fork (leaf 4587997) (.fork (leaf 123710025162959) (leaf 140202833862871)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 123710025212121) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134705544192197) (.fork (leaf 135805324288227) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136905372803273)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 141303956250857))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 140203773452495) (leaf 140203773255855))) (.fork (.fork (leaf 1223157303181730225354450518126) (leaf 4489711)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (leaf 138005152948451))) (.fork (.fork (leaf 138005287166179) (leaf 135805995344083)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 133605898215603))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576181) (leaf 134706483601589))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 140204444672243)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 141304358969591) (leaf 136905775554793))))) (.fork (.fork (.fork (leaf 136905775554745) (leaf 136905775456473)) (.fork (leaf 136905641238745) (leaf 136905641238713))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (leaf 140204578791611))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204310388959)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (leaf 4432411))) (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 4555263) (.fork (leaf 141304358969585) (leaf 141304358969569))))) (.fork (.fork (.fork (leaf 141304358904033) (leaf 141303956250849)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))))) (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (leaf 1679437) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 98416021889041) (.fork (leaf 99515533533201) (leaf 117107719839761)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 24 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 41 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 96217535471641)) (.fork (leaf 99516070404121) (leaf 117108256710681))) (.fork (.fork (leaf 137998977949721) (leaf 138000991215671)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))))) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 16107266160) (.fork (leaf 9866182672) (leaf 105562780467216)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 11 41 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 131951059927056)) (.fork (leaf 1204259) (leaf 11275493416))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 16107331696)) (.fork (leaf 11274616867) (leaf 12080930868))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (.fork (leaf 13825064995) (leaf 13825761358)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 1 32 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 105564391079976) (leaf 11274838056))) (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 131952670539816) (.fork (leaf 105564793733166) (leaf 113261375242286))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 105565196386356)) (.fork (leaf 12080144436) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 131953475846196)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩,⟨(jointC h 19 0 55 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 31 0 32 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 131954281152576) (leaf 13422362691))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 131954818023496) (leaf 116562057658446)) (.fork (leaf 117661569302606) (leaf 131955220676686))) (.fork (.fork (leaf 131955623329876) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2433163)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2465803) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3285003))))) (.fork (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3481739) (leaf 3530891))) (.fork (.fork (leaf 3580043) (leaf 3743883)) (.fork (leaf 3793035) (.fork (leaf 3940363) (leaf 3940491)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 1 38 1 (by decide)),⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 19932512272) (leaf 21543125008))) (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 32280543248) (.fork (leaf 33891155984) (leaf 2236563))))) (.fork (.fork (.fork (leaf 2433171) (leaf 2465939)) (.fork (leaf 2482323) (leaf 2629779))) (.fork (.fork (leaf 3022995) (leaf 3285139)) (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3530899)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 21 0 (by decide))⟩,⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3743891) (leaf 3940499))) (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2433059))))) (.fork (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3285027)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 35 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3481635) (leaf 3481763))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3596451) (.fork (leaf 3940387) (leaf 3940515))))) (.fork (.fork (.fork (leaf 4071587) (leaf 4136995)) (.fork (leaf 4137123) (leaf 4186275))) (.fork (.fork (leaf 18322096168) (leaf 19932708904)) (.fork (leaf 21543321640) (.fork (leaf 22080192552) (leaf 22348628008)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩,⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 26 1 (by decide)),⟨(endpointC h 16 0 47 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 62 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩,⟨(endpointC h 19 0 31 0 (by decide)),⟨(endpointC h 19 0 35 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764547112) (leaf 25569853480)) (.fork (leaf 26912030760) (leaf 29327949864))) (.fork (.fork (leaf 32280739880) (leaf 33354481704)) (.fork (leaf 33891352616) (.fork (leaf 18322145326) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (leaf 24764596270))) (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 33891401774)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩,⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩,⟨(endpointC h 19 0 59 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34294054958) (leaf 18322194484)) (.fork (leaf 19932807220) (leaf 21543419956))) (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 24764645428) (.fork (leaf 26912129076) (leaf 32280838196))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 33891450932)) (.fork (leaf 17516986432) (leaf 18322292800))) (.fork (.fork (leaf 19932905536) (leaf 21543518272)) (.fork (leaf 22080389184) (.fork (leaf 22348824640) (leaf 22885695552)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 62 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764743744) (leaf 26912227392)) (.fork (leaf 27449098304) (leaf 29328146496))) (.fork (.fork (leaf 31072976960) (leaf 32280936512)) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34294202432))))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 3022915)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3023043) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350723))) (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3579971) (.fork (leaf 3580099) (leaf 3743939))))) (.fork (.fork (.fork (leaf 3793091) (leaf 3940419)) (.fork (leaf 3940547) (leaf 4071491))) (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 18322358344) (.fork (leaf 19932971080) (leaf 21543583816)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 0 25 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080454728) (leaf 24764809288)) (.fork (leaf 25570115656) (leaf 26912292936))) (.fork (.fork (leaf 28925558856) (leaf 32281002056)) (.fork (leaf 33354743880) (.fork (leaf 33891614792) (leaf 18322407502))))) (.fork (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 20738326606) (leaf 21543632974))) (.fork (.fork (leaf 22080503886) (leaf 22348939342)) (.fork (leaf 24764858446) (.fork (leaf 25570164814) (leaf 26912342094)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩,⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩,⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩,⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27449213006) (leaf 28522954830)) (.fork (leaf 29328261198) (leaf 29462478926))) (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 19933069396))))) (.fork (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 24764907604) (leaf 26912391252))) (.fork (.fork (leaf 28523003988) (leaf 32281100372)) (.fork (leaf 33354842196) (.fork (leaf 33891713108) (leaf 18322473046)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 41 0 59 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 24764923990) (leaf 26912407638))) (.fork (.fork (leaf 18322686064) (leaf 19933298800)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 22080782448))))) (.fork (.fork (.fork (leaf 22349217904) (leaf 26912620656)) (.fork (leaf 27449491568) (.fork (leaf 28523233392) (leaf 29328539760)))) (.fork (.fork (leaf 31476023408) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34294595696)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩,⟨(endpointC h 55 0 11 1 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 8246941245443)))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 22541129293831) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (leaf 22541129293829))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (leaf 653673445696395303623195672580))) (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 25840603766799) (leaf 668530540958600925356459376646)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4342031)) (.fork (leaf 18143082831881) (leaf 79716807745551))) (.fork (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))))) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 29138736029701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 683387633859443150674689409028) (leaf 4243733)) (.fork (leaf 4342037) (.fork (leaf 47830433718279) (leaf 84114854322197))))) (.fork (.fork (.fork (leaf 48932092846101) (leaf 84114854322185)) (.fork (leaf 84118612484121) (leaf 693273020434023940974270644232))) (.fork (.fork (leaf 35737953378329) (leaf 4276505)) (.fork (leaf 85214231765019) (.fork (leaf 85218258296859) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 51129505521691) (.fork (leaf 34636831121435) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 18143888220177) (leaf 35736342732825))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293657) (.fork (leaf 713101823203226734181090525200) (leaf 713101823203226734181224742928))))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4227361)) (.fork (leaf 4292897) (leaf 4325665))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 723006552590849304252500951044))) (.fork (.fork (leaf 4374821) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4210983) (leaf 4358439))) (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4292907) (leaf 95111044505643))) (.fork (.fork (leaf 95110776053797) (leaf 95110776053773)) (.fork (leaf 95111044505637) (.fork (leaf 95111044505613) (leaf 95111849812005))))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445)))))) (.fork (.fork (.fork (.fork (leaf 61026184060943) (leaf 34637770743847)) (.fork (leaf 25841409253391) (leaf 61027123585067))) (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558))))) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 757673105447744466510940487698) (leaf 4210995))))) (.fork (.fork (.fork (leaf 31339638579221) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 4243765) (leaf 34638307680295)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 35737953558569)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 772530199529286403885239795736) (.fork (leaf 4276537) (leaf 34638576115739))))) (.fork (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 32439015923739) (leaf 67623924949019))) (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 35738221977645) (leaf 68723839311917)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (leaf 35738356211759))) (.fork (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)) (.fork (leaf 4211007) (.fork (leaf 4358463) (leaf 35738356228129))))) (.fork (.fork (.fork (leaf 70922862583841) (leaf 70922862534689)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 46734412128261) (leaf 55530505150469))) (.fork (.fork (leaf 44535388905541) (leaf 48933972287557)) (.fork (leaf 51132995575877) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106505287) (leaf 4211015)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 4211019) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 117103961743381)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507588)) (.fork (leaf 4243797) (leaf 4342101))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 4211031)) (.fork (leaf 48934106603593) (.fork (leaf 48934106505241) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 851768033450251791294591041560) (leaf 4276569)) (.fork (leaf 4342105) (leaf 51133398212635))) (.fork (.fork (leaf 67626206978075) (leaf 67626072629275)) (.fork (leaf 68725718605901) (.fork (leaf 68725718556749) (leaf 68725718556701)))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 4366867)) (.fork (leaf 124801751228515) (leaf 124802288099427))) (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (.fork (leaf 57731139264581) (leaf 64328209031237)) (.fork (leaf 61029942616163) (.fork (leaf 57731273482279) (leaf 61029808365639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 57731273269289) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (.fork (leaf 891386950410702958152473182248) (leaf 891386950410734484999266664520))))) (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4358505) (leaf 67627415068771))) (.fork (.fork (leaf 61030076801099) (leaf 61030076801067)) (.fork (leaf 67627146567755) (.fork (leaf 58830516477995) (leaf 68726792478765)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 62129856929839) (leaf 62129856897071)) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 906244044492249402425136169038) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4260207) (leaf 62129856913489)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (leaf 4391281))) (.fork (.fork (leaf 67627817787491) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 68727329415221) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138131064978430174593076) (leaf 4243829))) (.fork (.fork (leaf 4301323) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))))) (.fork (.fork (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 70926889607261)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4325757) (leaf 69827243663423)) (.fork (leaf 4235779) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4407683) (leaf 4432411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4505989)) (.fork (leaf 4571525) (leaf 78624276406403))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 85221614641283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))))) (.fork (.fork (.fork (leaf 114912857825423) (leaf 4456847)) (.fork (leaf 4489615) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 101716973527189) (leaf 119311307055253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134704470073493) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (.fork (leaf 118209782161559) (leaf 101717107744919)) (.fork (leaf 119311441272983) (.fork (leaf 119307280506905) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4571545) (leaf 87421711769627))) (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4571547) (leaf 121506572230805)) (.fork (leaf 121508719730843) (.fork (leaf 87421577519247) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 100616656707719) (leaf 101717107876007)) (.fork (leaf 105015642808487) (.fork (leaf 97318121824393) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873)))))) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561))) (.fork (.fork (leaf 129204361732267) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 140203773124783) (.fork (leaf 4407727) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4506031) (leaf 4571567)) (.fork (leaf 97318524526761) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 132503030833297) (leaf 133602945179827)))))) (.fork (.fork (.fork (.fork (leaf 101717107974323) (leaf 134702322327605)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 136905640845493))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4555189)))) (.fork (.fork (leaf 4571573) (leaf 105015642841239)) (.fork (leaf 100617327796375) (.fork (leaf 135801968418967) (leaf 105015642742935))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135801968320663) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 136905775063223)) (.fork (leaf 4407735) (.fork (leaf 101717107974313) (leaf 101717107974297))))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 103916399665325)))))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 140200551866551) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 119311307448517) (leaf 4473285))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4587973)) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 4407751) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))) (.fork (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)) (.fork (leaf 4407755) (leaf 122609439662223))) (.fork (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)) (.fork (leaf 132507191877839) (leaf 140203773386959))) (.fork (.fork (leaf 4407759) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132506252353743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 141303419248849) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4587987)) (.fork (leaf 134705007206549) (leaf 134705007206485))) (.fork (.fork (leaf 134704470204565) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 123709890961621) (leaf 136905641107669)))))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 135804653068375) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4407767)) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 141303956119769) (leaf 122610379350171)) (.fork (leaf 121510733439131) (.fork (leaf 138003542139035) (leaf 123709890978005))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 1178595087880760525202285363292)) (.fork (leaf 4424157) (leaf 4440541))) (.fork (.fork (leaf 4489693) (leaf 4538845)) (.fork (leaf 4587997) (.fork (leaf 123710025162959) (leaf 140202833862871)))))) (.fork (.fork (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 123710025212121) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134705544192197) (.fork (leaf 135805324288227) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136905372803273)))))) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 141303956250857))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 132507057873069) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 140203773452495) (leaf 140203773255855))) (.fork (.fork (leaf 1223157303181730225354450518126) (leaf 4489711)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (leaf 138005152948451))) (.fork (.fork (leaf 138005287166179) (leaf 135805995344083)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 133605898215603))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576181) (leaf 134706483601589))) (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 140204444672243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 141304358969591) (leaf 136905775554793))))) (.fork (.fork (.fork (leaf 136905775554745) (leaf 136905775456473)) (.fork (leaf 136905641238745) (leaf 136905641238713))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 140204578857083)) (.fork (leaf 140204578791643) (leaf 140204578791611))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204310388959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (leaf 4432411))) (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 4555263) (.fork (leaf 141304358969585) (leaf 141304358969569))))) (.fork (.fork (.fork (leaf 141304358904033) (leaf 141303956250849)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))))) (.fork (.fork (.fork (leaf 1597507) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (leaf 1679437) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))))) (.fork (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 84122370514961) (leaf 96216998600721)) (.fork (leaf 98416021889041) (.fork (leaf 99515533533201) (leaf 117107719839761)))))) (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 96217535471641)) (.fork (leaf 99516070404121) (leaf 117108256710681))) (.fork (.fork (leaf 137998977949721) (leaf 138000991215671)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))))) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 16107266160) (.fork (leaf 9866182672) (leaf 105562780467216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 131951059927056)) (.fork (leaf 1204259) (leaf 11275493416))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13825630286) (leaf 16107331696)) (.fork (leaf 11274616867) (leaf 12080930868))) (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 1335363) (.fork (leaf 13825064995) (leaf 13825761358)))))) (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 105564391079976) (leaf 11274838056))) (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 131952670539816) (.fork (leaf 105564793733166) (leaf 113261375242286))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 105565196386356)) (.fork (leaf 12080144436) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 131953475846196)) (.fork (leaf 12885450816) (.fork (leaf 13087801408) (leaf 109964048269376)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 131954281152576) (leaf 13422362691))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 131954818023496) (leaf 116562057658446)) (.fork (leaf 117661569302606) (leaf 131955220676686))) (.fork (.fork (leaf 131955623329876) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2433163)))))) (.fork (.fork (.fork (.fork (leaf 2465803) (leaf 2629643)) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3285003))))) (.fork (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3481739) (leaf 3530891))) (.fork (.fork (leaf 3580043) (leaf 3743883)) (.fork (leaf 3793035) (.fork (leaf 3940363) (leaf 3940491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 19932512272) (leaf 21543125008))) (.fork (.fork (leaf 24764350480) (leaf 25569656848)) (.fork (leaf 32280543248) (.fork (leaf 33891155984) (leaf 2236563))))) (.fork (.fork (.fork (leaf 2433171) (leaf 2465939)) (.fork (leaf 2482323) (leaf 2629779))) (.fork (.fork (leaf 3022995) (leaf 3285139)) (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3530899)))))) (.fork (.fork (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3743891) (leaf 3940499))) (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2433059))))) (.fork (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3285027))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3481635) (leaf 3481763))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3596451) (.fork (leaf 3940387) (leaf 3940515))))) (.fork (.fork (.fork (leaf 4071587) (leaf 4136995)) (.fork (leaf 4137123) (leaf 4186275))) (.fork (.fork (leaf 18322096168) (leaf 19932708904)) (.fork (leaf 21543321640) (.fork (leaf 22080192552) (leaf 22348628008)))))) (.fork (.fork (.fork (.fork (leaf 24764547112) (leaf 25569853480)) (.fork (leaf 26912030760) (leaf 29327949864))) (.fork (.fork (leaf 32280739880) (leaf 33354481704)) (.fork (leaf 33891352616) (.fork (leaf 18322145326) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (leaf 24764596270))) (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 33891401774))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34294054958) (leaf 18322194484)) (.fork (leaf 19932807220) (leaf 21543419956))) (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 24764645428) (.fork (leaf 26912129076) (leaf 32280838196))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 33891450932)) (.fork (leaf 17516986432) (leaf 18322292800))) (.fork (.fork (leaf 19932905536) (leaf 21543518272)) (.fork (leaf 22080389184) (.fork (leaf 22348824640) (leaf 22885695552)))))) (.fork (.fork (.fork (.fork (leaf 24764743744) (leaf 26912227392)) (.fork (leaf 27449098304) (leaf 29328146496))) (.fork (.fork (leaf 31072976960) (leaf 32280936512)) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34294202432))))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 3022915)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3023043) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350723))) (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3579971) (.fork (leaf 3580099) (leaf 3743939))))) (.fork (.fork (.fork (leaf 3793091) (leaf 3940419)) (.fork (leaf 3940547) (leaf 4071491))) (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 18322358344) (.fork (leaf 19932971080) (leaf 21543583816)))))) (.fork (.fork (.fork (.fork (leaf 22080454728) (leaf 24764809288)) (.fork (leaf 25570115656) (leaf 26912292936))) (.fork (.fork (leaf 28925558856) (leaf 32281002056)) (.fork (leaf 33354743880) (.fork (leaf 33891614792) (leaf 18322407502))))) (.fork (.fork (.fork (leaf 19933020238) (leaf 20335673422)) (.fork (leaf 20738326606) (leaf 21543632974))) (.fork (.fork (leaf 22080503886) (leaf 22348939342)) (.fork (leaf 24764858446) (.fork (leaf 25570164814) (leaf 26912342094))))))) (.fork (.fork (.fork (.fork (.fork (leaf 27449213006) (leaf 28522954830)) (.fork (leaf 29328261198) (leaf 29462478926))) (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 19933069396))))) (.fork (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 24764907604) (leaf 26912391252))) (.fork (.fork (leaf 28523003988) (leaf 32281100372)) (.fork (leaf 33354842196) (.fork (leaf 33891713108) (leaf 18322473046)))))) (.fork (.fork (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 24764923990) (leaf 26912407638))) (.fork (.fork (leaf 18322686064) (leaf 19933298800)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 22080782448))))) (.fork (.fork (.fork (leaf 22349217904) (leaf 26912620656)) (.fork (leaf 27449491568) (.fork (leaf 28523233392) (leaf 29328539760)))) (.fork (.fork (leaf 31476023408) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34294595696))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,29856974738307892275596510602104835,329669314667782341886561420658827857924,1862084285640941804983915515912,19959713518988996835090832587165707,334986226650931677965469319433167835152,26611551472501694385986224773140499,2535586541190792238241093783572,43974660955555465882030788471492629,4476666847251496850742612987926,204715715923834479875035254791665913881,180786690887054981592196098807461842970,2795589178279578608743152335584827031729545696354209435678,43567507215594198805125342282715168,42512821916204311943080085215842337,38944762048520955777485351886524452,329669314529127012267222960764056244263,43567269502090665129625028923592748,17525824332698954829484502415052856,4753999269073820604872522731578,139864739899,271180037251692689122361962511932854332,145237708861,281815159004971260743622292214492958783,3644650234838908665822849798208,147387617345,129130860611,42269670743487100654289191162679365,29856974738307892383682901658996806,2308629782568823610469485178274284269998151,2951377208353343733151826251848,149531234377,129667010634,139865002059,149533528140,133428187214,129667797072,146311647313,146312695890,281811264772426257750606996552715341908,142013272149,3644632100508856551023087980630,285803329829589708031888176537700601944,1287211731688800043706501192404475069912759643485245530,42918648374063510722972253082226780,3288099320137791868688260272221,3288099321908733349556975439967,3268289863133344097525284802656,162180745131974368052331511499049046118,26611640623527778859129845882032239,220668398984603230484223859161219600498,28336847139157318602867,20202993461656632660168403024515195,196739374274607258476056057037340283004,165507709363887598303178815305151680641,212692057483891333409445140783845380226,212692057483891333409445134186775613571,212692057483963869696491774885640048772,3624840776063483376198047174799,225985960004859882678661500509356691600,24015492156778941693797094019338385,947461101360763281642352238234189933482138,24016036828635119678110564402598044,6253327184633818293190945643651678818068073053935724040461,186099059659935641976475227023529480462,334986226650931676194581820187061522703,281815159004983351034998308820271501584,28162481978542656929936498169033225294465299967610347788450585234097049880,329669314608361220000863099292069925145,2177964678688214697677821434983189379027226,170161873984513546615999469673901396266,169496772555090559712900302500565553463,34401264525765547754731697400451385,165508114913033589042080036710906237249,265862476172014914599720371987679809992,28162481978542656905386633211364693813015108491124577346693683615094804937,26936109646286007343011323707789770,2341300876828104719811334990829858818789835,43162096766047774152942870219264460,165507141456402981201559772314710315473,50021464186260888187832336363936745465148999356671690594882008,28162481978542656905386633211364693813015108491124582364442302830551011816,28162481990067817646776938029659960850358766681176132788207939164145226231,490408570931313512420478891531464712298065619083215805287209210367]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 245714867658964010539229845555605008273018363555667568450509833539799950110455296404821624278983454797221134466231944646874796527306029477061443680645398787950610844421420425094203837992321509802698480580548206307296260984859241843210843871713280281404282502668734750688549862072888252698884432593605220867253664812470988414946552172601243669177067801984641264272008627595967769299406058060398056903230776692342923708891905602474685013503606851799633688876755628335057078138089515839805035776044856829789810015453607944405341111578808099491807036734348496848028961131795606956653337670401752443038425553443819705751302415139257343900305124839563804706751209619531287747976612284766088040951482553749540163556106052683250941700721876773845125954975166721770338672511311219682092035341191393114207597240789100273620837299242007529904718069306919800314511632556441465361359227325210222401862061245373011318244032047286021274217782231644222749591491362607017570604055031438853092268363975629821397592067777832367426453626602002451628714151942845960409871310079052621893595206908791982290576074555832393532196887371388119522978883376047482367474258310419209386490665178382806363264758699911436339863973622149683005153347882982619304195401312324218737477278111039040086913321247071346035113149710920473808070366979968222767201658908557566327575536621756994599628707271048001703258170489822964280481370468462465490561344019912997062117128813656646797775455984895028610358345987689354762084857756921474634850097388922798302065488820868105398501687702466435530783381421701660121932849217258134499257501319511181292045118500884967627503688013795812251183131346692693862587091862917011977843330291562813634160712994402349945320610810941061812731599692117133599779070571945651386015082083489827162046325419415979276267491790438884535900747975114973120659815671709658232405418111163487256881075098476739160606878943727370915898819358335914222166678476188242455968426241600887416812538961729093299457662399210101714824427171468582215271239174795738927575713932787414597034349163728325485495735953045517205504053663651757545553584261875805516242986482076585993033739456324572872536742380976866116348529812015981409797490828779725479897818300687921662976529924332813001987049312923424608725097142103351468645669652363691241887934711467589845174418925287197320541569769979660944703009998104139855012664651770835173701715765631724975253830782242642546228093640074862432349383487003790854469069932258628156136353373377448083344211024054128397725413493855419678376622459886040372396384375206671117069450455843419126902114578736021952832669604879281041401519139542961009087813890013917467941822680142793338310330895539727303697413081063708006328292930494395059346913995893047558837551691415093163142244651980287476270419790535070504879923422083549875735277533005407474098895253901298983141946315038868027337357009742195235505486509028523375505574592642061222917770745289871207454323498947093261183576064686639539156767149725910869814147471550839532496136063116888274024063864478965373311921921983552641334798897153322716397700574590719029904986011257096805520225315947371042770266199593667659750)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24990355211791360284353322327609931,2308641084901010426155525582032168899842645,220668398865760987745790957904384791139,43242750948432238402841872903017061,180786690857339584946068513693184037478,40242836255903469238386607994999569,285803329997958015855437189731939980051,271180037251692689122488069898568995604,271179793743935201531046476141237637909,4199373111202938668743448072982,34401432955729768821830085427598104,204715715329584574506237204186199102238,265862476172014914599720371986606068511,38944762048520955705410162441327394,21073670944685004915776255221655488177020781649944467762929054392144462048495113658869854568217938779577640882918834978263844,334986226650931677965451236856615932710,265862475835286759219624245176182510376,2911758290802637286683556647721,271180767438245461506337321580575331117,289791500535351403257753963260164870959,314022167692855073746685016477933382962625095990431283208412928849354024962800198569092148261847404914485317632889649,4912455596463784758257670165299,38944752137747086612768778280244021,38944752137747086360565000124240694,180786691213871151963536491380830638903,40891863459700451058728490971697977,334986145461866095073265998020944335674,289791500822561956476607493682885169979,311059148824479106845913790120268010300,1644360053833649465157786344317810989503293,22068687848796335998934887491474240,41657524977320113908159717963498964063937754141509,285803329997958016003047179914728379206,42594189297145527381072347183256392,34401314102605517420796239815283531,35374632025900666463176820036080461,4912455596463820795857493037905,38944762012252738377101318684676946,212692057454238801643915383324452229974,152295843300919278332164461060485253946633382800843246874902339332879375543265301688653084218701747031,329669314529127012267078770800868201304,44542568424457712653901311507501914,41945152189828673927506035142103899,24016036850396227171037260188619615,191421813670335937805101588467052712802,30830530399281991810323858977592165,150108592576136266407791958833367632581280213369950034438476568726469422544065925765429571041678693223,2373977959347879584934389398718513078211434,26611551472501694331934218119287659,29856974723799453788243500499112813,1644360053834124834132871930343378427253614,220668398984575424452448907742681633647,22392612138036380899976930207601520,40242836263157024156072184019194739,1481004570367263352856031381048371540398965,265862475865002157194043504385235358583,314022167380876539275424378865176283629601280972251235845100800734752557933843601629374214716063308458127763116757883,281815158995077412869076046160164295548,32453915510862602248077773164024702,42837340469862738669863241236419460,43486615319706200879726026239841161,149835186235538391374247067939256252294999589758558229279720312098305661074345637347017231992879158158,150928811597929897336433319052815062977676174474004835497933197401510637573945325308628988581390685071,45110475893359959425771834543510418,45434994447018386152554990564086675,138791064468,138792375189,138791195542,138790015895,138790802328,138791588761,138791850906,138791981979,138793161628,41944676733798531495709248820712349,41944914447302065171209562179834782,5120248157181329974775091893151,139867362208,139863954338,139865789347,139866051492,139867100069,42269195287456958222492404841288614,5159862238438462143571863868327,145238496168,145239020457,145240331178,145237971883,145238627244,145238758317,145238889390,147921341851353254483419456606250011215927043939056822002050798120059469544866549842206057864655639471,147921341851353255940421128490528333600315566506526668397847762817696952200046183414196657962983986096,146312958898,149014967213744760445605707719808821898603628654503428220263683423264446044466237803817814453167166387,44218049870799285927118155486925748,140937827254,140938351543,140938875832,140939400121,140939924410,140940448699,42593713841115384949275560861864892,142011306941,142012093374,142013141951,142014452672,42918232394773811676058716882441153,143086883778,143085048771,143084983237,143085179846,143086949319,143087014856,143087277001,143087408074,43242988661935772078342186262139851,144158790604,144159577037,43568240126875587017214257424110542,147384472527,147385390032,147386438609,147384996818,147386045395,147385914324,148457952213,148461097942,148458738647,148459787224,148458935257,148459656154,151202217938527772369978209946926443263956798085396640656689454029674399043665613727041327630190220252,44867086978116139380684467528078301,149531956190,149531694047,149534315488,149534184417,150605698018,150606615523,150605435876,150606222309,150606418918,153389468663310784294350712174044064629309967516289853093115224636084352042864989650264840807213274088,153389468663310785751352384058322387013698490083759699488912189333721834698044623222255440905541620713,42269848960903835281478738002482154,42594367514562262008261894023058411,43243404621879115461828206064210924,127616597381139409817474135336864093165,43162037289307330768059620097659886,8762595218031459531729805416698863,8762595218031459531729811590747120,42269611266746657269405941041075185,44217594224227918884573400583508978,44866631331544772338139712624661491,45515668438861625791706024665814004,34401264526974030852492955592594421,40242836246231619887554211526120438,26936753373896771997326899487871991,1043790776783019820573229828232141828979803435717658189706966882007915534055909035158315414782181143319544,1043790776783019820573229828230332577585470370164164893066206133447708190545508401345198890032057500668921,36672854840490146402280107889759226,2931508511770125558515583161339,2931578632419250345192301827068,2931520601028285667213412930557,37159692081219339868212979138925566,32291636424574613711617968346076159]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 8517579913251521414670936990942239465872940603056121344755203527701336183756806894787458257330250039568722116423384754910381639094773321375574954934356715828708997795254801040256700098089633097926137300095218305581776431840132311423046445305416334253078758823315083339756166668845282517127043694484192346607338836405428254975875079690840881458615593585066820168044135862357756198443417609887366747018024422930242979475162416882869263094322031697747362479365337978293701625278001227727908809237781242569115109683113368741957182870310376598011150003501126177979582099968472299371747290543994090006320175878898736163378045034117413746345614195419569402543014839033142907797033826392025913220458111714388908433514688355808374265047631012554858801069783557891596544660498085736303530830290193563849055164882521464922159911056614274199034477956756627671151643357777625183842069622404235217738264764926955429968798953604188614490265840940431948873561669216281760504842282629916554947158983692260584310565533901141849090624329522768121545413164221309262393020761933464649133676686981856569460906214961640863718104912395021534282922472507650025526701301282241739206048227795307480042933815153848590471469719496235820503863516837131739346952329308585621748715180096431417524837246036716795430311435672481815523719998587110193917559569156140355143015860533573414558557476850274177787266553753985166195988173982201828337081913971017368498439835461768924135969208053340932511727104782869889208940120489773018496248420321520163037840032807280118852160438391803985754789340353111474397288453390553331870994299513276787821696127091567164569942715110131226860930642653166695492865577919434954229171510765292540256175807440119524895576840553505886366241468208296672053332651029611741436511082177719228529172667069376098012041563351674160437223144940681476854136135954822148755352109525151146204220441548845985702745713404358122697320089122065291428357842455215391405559681174020611520447921265746778407103190297937450433580615874766591797838882042595947983485082007720021339311100535437023762185208077835569214150769165323808197941229793965339560521400911051001928272233175958146378285027913952734364101817109174877037207508969484406443018381044920345172254918696100521412870029713743656892941460094702565277418432671237230099037167734176165385904684878066749261678381502269597155321858520297848502487035236747009031537426989008363167584768505177034540831304939798130522971058334674167526635755933544383400683162006448791825892329844039356624672258375404185437896526503711138122529179941624459172445462360891040456516457104763032758334790717489809691558677627330032710423265903891629631269759641131082533117779082282875218224955376785551860906430585813520654668894445404519375829343369957052704912025545326974674418622704486996350369232378909909100108624417978603648343107376316829986722919809855896678340490675498833506676176005447193651908049259275855007420495447574704011483248792102327405029996660226712868282431746734479646080919812498802599884881600681577540670945593856272157757414888168252987874918820063543357946622082219516246441384084341631635080956644707133094905048243293721789987427273132442624528431137078293507783879981954167150802124435034709571301139436520540848489989789085850202782160321319584632778707038192454553419343193912605992516683333836489854984867459039998897096584276269037413615272824862667023147981997119456470693046246757283696496912683635488267118737525653100803440873362517281076073995044118477905628698204373303390311284570792553755535333494358411118177341843737308387381982534062177769138508312908691696166011164954124)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2733434475017242671953838478336,3763492480381300689683561190401,2614577723545570838075144279042,3644650234838872628229737812995,3624840776211147409582807520260,2674044787859293618926168249349,4753999269073784576075503768584,4516285764802221305012859180041,4516285765982939033117443494922,4516285765982939033116906624011,4912455596463784758257938600972,2931567749578026538715247285261,2931509719957967308410813944846,3248480404358026903089242706959,3248480404358026903088705836048,3684254645279851767947855533073,5051104882929962842485103203346,3565412399737351657696087249939,4516285765982939033117445461013,4516266421989107470946063881238,3565412400770423373424914338839,3288099321908733349558586053656,3288099321908679299764377228313,4753999269073820613670764811290,4753999269073820613670763238427,4753999269073820613668615754780,4199315081582879438439014732829,4199373110022220940639400629278,4199373111202938668743985861663,4912455596463820795851050587168,4912437462133768681051288769569,4892629212726920901417802077218,4714380351523042100809141457955,3406956073380423191238183490596,3090043418600422826864724939813,3644650234838908665829292250150,3149471793893482829642153792551,2931567748397308810611199841323,3248480404358026903089244673068,3248461060364195340917863093293,3248480403177309174984658392110,3248480404357900795702069695535,4496476307207549781085215986736,4476666848432160529054062220337,281816538684205374286563181400411247666,24015492156778941549673108507726899,26936159182022499016046890506032180,4753998063689829875798022034486,40242836246231324739633639013782584,4199373111055364716153771660345,34401264525766285732600836907078715,26936277996459205673996728802874428,40891863459700451058748290502497341,157130338340917974085266258838436898182709917422655,34888101768912445249870628528559168,35374939035030261663501614721930306,26936753373896771997313703469290564,354244615838900883189965544579389297734,281815565128545608079776399151200638023,265862394982955378107340423002442961993,34401264525766285750615235419706443,314022468434732631766967415608063219902237430030661805733915962634736095336584252644435078753841490021101425009988687,285803330275256584802972368094839116881,30830976061325863755319075576910933,252563705030931376126233574522846286935,1211771632446285864209556326897961567529964754169823085104901668711689534230721573936479384237638462575705,5457542365090736139627674223976383963713820123138124881153914880678727339216902470822113070652727349844547824153071293534,30830530399283615249872336041448544,265863855375867962913309200399693517921,372203474579307724337596985681841820771,38944762012251852933385782236812391,1742373338559495459771904199387447418688616,2874788520043643710325391624171279861748841,212692057483963869696599885472127685738,329669314667782341296247582706665690220,1229689590383708297894015865142509121660574812799173058226263262089758860474155154855069468531267804959853,38944762048520955687397962955101294,1677031144686099795064038543006562897466480,212692057483963869696491781488079017073,41378641290187205579067107781088372,3763633938869511260075741549686,175397146440018657051985400766827420561547909272695,3644650234838800511252675728506,41378651200962255605644567039120507,41378641290188386404914592797889660,30830530399283615249887734573470845,1287211731689061390534399006215223190654449637381280895,38944762048524497642419495325668483,41378651200962698327502338215842950,26936109645077081523396694264648839,26611383109028836191610010159289481,38944762048524497642430492320994443,8141604095638547892120304075643675190909192072249525736593,1256566527289841944939321034129769750465866269028630257977791073278272740293048734974024295134836927075475,5620408538847735341439116704470729969573631125,2945653665003042088581688901435088437089430,3644650234838314113696827479192,200727544564406592507241439458740343962,334986226650931677965469251263178478748,4516285765982921018718397142174,3288099320875715681430851163295,24989711445502495691966087917868192,34401432944849288871359028661458082,24502874186638529325942269346518179,1238648569352419511254861495885222196240893105050753061698591160470562405323607447410977275188664070149285,34401264526974473646414915732411558,369546073282943220349425811689477051560,334986145461851586930250754379193521322,829430722490882611886499883763293505882429414782748005968207811755,372204042546194121397460360335843202221,127415866306523460807250143199829652519126895690828699266467717452444079035688838339405200879391970483,265862476172013705378482625205320029364,751327671079381300143742187551609514912241527158019253,34401264547527393225536329593558198,36997412994932236667391094057833656,5268825141150053860269454464185,38944762048520955777487549569143994,904041075565377917918433631717740013201130757940319420,2931567749430452586125570872512,285803329839493228493781202322612229314,38944762048520955777469957113124036,371667484778013223283355449939356124286414206431029194999109552503008417326736202749836831577627100651279737209382083881743783120,2923765917118564074844770685184097810453713,10073617124423338400792209683261267759864777127363363625622135509216851532075159280653228192097220038460806354,329669314608361220295993045049566205140,3049099504547007381474554782094345973372120,334986226591506925170187436274468263129,2931567750906282192812317611226,265862475864986437616253205729169937628,24015403015424558925480083706877150,180786690857339584945564070951157765343,3248480403915305045320213468385,334986226650931673833344533357150344418,348928272010818129802198241841128772836,25800472935574820990574969593107685,40242836263157024156074383580239078,334986226591504507318584238012697941224,334986226591506929154738201590283113705,334986226591503298392206174830169167082,3049094187148236516265884678856758157972715,334985658654310537019091836544430642412,152295843300919278332164461060485253946633382800864200424099759940002968004127312221032374938630198510,37484250253795317373508972888429807,150108592576136266407791958833367726944385561897194145825993418974601741012634580754744514305121686769,271182714529760371142857923549102609651,446096283949101959950210294,271182714529760371142984030935738750200,353583896776798888393265819896591226106,1030085803425866628615685379325,11683460271360928952060639893886208,1101589333251067489066889520813367703064002036593366273,147926214596235318415193077507825325394785265226812420597624236493339731724007270288112665314675758338,138253991962742876746046859520825103620,150108592576136266407791958833367632581280213369970987987673989333593015004927936297808861761607144710,680998442652925369875409826309768366616802510973274087795545070967482709319345863490168533877794429298521871227131144,116933334073062274364467678859900350938675508712715,37484418596715551046588189586691341,41378651200962698327495732555650319,137187071248,354245183993966258135752028319805183251,1611651070329456825902422628406545120236821,289791500535351403848500148974770361623,2814898825899734948486219871193763530478872,334986226591504507170451836862151267609,26449272401930184010181749831210266,151202217938527772369978209946926443263956798085417594205886874636797991504527624259420618350118671644,289791500574969112473386972039515608351,289791500574969112473386983034631886112,446104400660633770826765601,289791500535351403996074101564446774563,79197345060,2024940593019942163722421829222681956031770860142014785390996446943700409037149736883334518058,2024940593019823564579646205262885492120832505840433247293900183810036613120658823450890179885,362234832558000212017263669949102101807,212692056859965925798992848436161451313,153389468663310784719324361878580377563236640474363871056226808529608714290152925795050450979309851955,29856945013239396436858044321010996,200727545634048443732645679314963469623,3644650234838908665820970751290,22124680549787531966599505094049096421189522749,24015403000916416018380011912566078,26611551471292030570492455897830720,25963385847163809301628271050364226,34400789156790462168706140703266116,329669314667782341296247521126498342217,212692057483891333704665103561531364682,24016086405474498940258565040117068,1101598098692527218811876144030529353169053120180229455,24015403015424706445376282910922064,29856974738307892383735682780534098,30830530399283615249872344632399187,329669314529122173022133540928552867156,24014927634359181999515119844037974,212692057483891332376283350875260327256,26936109645077081469344695127151961,34401432907372293315395946845312348,29856974738307892383735677411693917,24015095995414188626730668753360222,24015016763624011405781651561878880,252563705030939839788697532302248220001,334986226650931677965451300636611843429,157130338433510667773913501818234581623533955618153,40242836263157024156133766066607466,130423336053089160545441110673587362677490211059380968906441597966417328206451176028408552546799555947,127415866306520974191068094266398019724788863545430284798120865899378441228694920172154937437352727916,3288119872614595078127415235953,24989711416483701102559725712348531,34401264547527393225527532158752116,354245183993957794326849152608494523768,180789044280397931634582743388680099194,289791906767859638938543304787067803006,180786690887050145888953636101090940288,29856826167367962083766625080087938,3049095516376232303599166139747339716334980,153389468663310784294350712174044158992415316043533964480632074884216670511433644639579784070656267654,10294171510061052492078025514073227283883964609965274877992331751573686543287003251964044592800710672617936264,348267877318712142683245419468543038858,29856826167367962137818616701556107,29856826167367962137818615895332236,38332784148911543084645833467003255182961372238433819606711241320030713208110599005740384416661255565254825448847,34401432944848993723449451261203856,265862476172014913714006429475520648594,1742373334908632020553660800057733929145747,4199393661761154389335370634645,354245183993957793293813470082250151319,36997502145959058920225662143010201,346274602856122751956330644648507905434,359053624936848659371365789,2703702151933648721566110946719,24015403004542750683273349849847200,26611551472500956462171267321206177,1780496275859685232417187342028922832232236809177471839126814304762803653991253693413252502948,214361797380819262619868895723232212011670213197025480424762871069687056085890669377328552,1756051844143671399381965993764718280799635313045795572884227380169393840759657945846943684013,14185327922607370798342062294072815114539317284069002480672443450211023900422835719639841739216303,162184233775764140360870569237741704625,212692057483891332376283350872844178867,196739779833645886687998519554443842997,281815159004974888111431000675795244470,204715715834672573900997489475398571447,40242836246231324739686423089124792,40242836255903469238423998906766777,334986226591490000208712833665045632442,36997412994932974555168432090944955,329669314608361220295884897078341965244,271179956122054274515806374113321948607,4679294934583850790194040221947078162872810378257203636245439986125398668161090861054566386852022863769212352,307070978079091239923713595659675702721,40891873363221060201375107441268162,2901971893439053865579837921443282954589635,13732644744760477662857886165045544297675492750495447061957,40242836246230734389795478748698054,13732644744760477662855890700261011295910196827287830566347,334986226591490001536878406972133348812,40891873363221060489669272447751630,24014927624687332720740317417149904,110356576607101798486824804139141376371162039457235,5051103673118321141768980501975,44706482361501979054023054600789240047263850452731117680558804273934834677988474680689232016905667650500806722982916432958937,957917872726771150242440230061687923431199852678354394,29856974723800044570442618959861211,334986145461862468295644954169500767709,40242836263157024156111775565616606,34888270128757788061640817137620448,38944762048520955543267370710373857,38944762012252738377101307678594530,34400759437766595860423767918646755,4199373110760162767775937893861,24015403025097441311990608369849830,40242836246231324739686415571916264,2896650335486922270927977336381814061733353,271180036964461581656322212317681587693,329669314529129429085700331937922979310,271180767418438420582623331999615292911,3644646608061341673967591003632,3050580465614582504431130121714,329669233478722800228498581110063011316,6794624082069071378408971651600285636096213562630155426063444928632313,40242826342710420034693485685020155,4753998062509238274873430644220,2525822059446141796254522311335577134486967935522488555006,38944454999495923014056276311152127]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1039552754191362740738399738659177722752659430423795243762683181953715996898935578392862096144973890901646148445053610913393615619801791025551668638438712212769372328746076959390426605168116876029418391472284135954129445191089955646455760570328404632455147454012283229143309238259189060337837178813944117548911285005602763909367728106411593376716924652473815445942990058529999355409146302268692924355821993611267520665844745311013625642545228621002587487649526171379681480571732964081643016954674540859937704077549846708519698723301187644447998446165531745561007880187050658587357067568195051500047186561643723488913082986056222421929457178592834614282150187402057808782869215381618888945151337308296210669077162963556440606971232452410344836876014453218955907397083434018398726654363392299330677054291595596953679528614278053348261098789507468640285348008042365943291366018127117869708352742140036818030153579430463625236350813536906402557489908665012466446011128709588065018846518980468674972627599917279595971884201789468835555359478315116584083154790270585863968812806596325123243391442837134580911578579534540989795272488225297325949423950975984290064715782869275143279072387209363494865398708522820730509328812564519995421438650431170534921293434561538748087754270937395082517907598443451788936474788271135829632929531711908852535986281703305900282627106095547887586625916251195125794903732402590067463594974937262912627367749167834529828430394324176200060076925660274931613182443822900526760733174421192142387396384437963088928126774157987891048399976518200103698654550075538645460423493665224155689655941124091896315596462137395460184264107738747370503261496736282638317558673320817803808206010156109140991606731674807560738476574510063101118976661455604915603671302765703311451488555795130331133666887485294244855693829864180042247777806490896532989446246476766916109190311808984738903912803926036467048349958512228502243823136553325178188461311637159251949461937881430022905405003092106332077896094769486978039053395602251805767069134367547851841579163689103223752922007530018580548283786834255109995176929392790466777766052986239360847941663023055916762975087423862812907096737643869513296608912020611002684385987825679509962535799114998567805318099417249222086776288379202250229143781141246334623648204544831823816197974330538863046855485248311932096085446305538969170663785625474000413274268244325727908341705004472866742870220183521842865463700107019444789187835270733167913862821995001923558388116802392037313073773096299505295525056096733138148927682868161665677504892006974125454160353570829484597477483470518462404321668656674048570843230521020176481414111782995149612972011150708669187092553788390443100022076259272577281668400210599159481022373721155407875316353770595529350069362230168774549109109158244577285042912539620246103892526718949262241872843887246273526124284110076055723956569361834886217423470804926245419608907392801468642510994037803303274465570907632354669220819140318999225513007954903016831589465567370143224829968661775328473183514261599414616562984123647305591500771131235325580954502975558301333814902957562188541566276320076453387453532454780597777806639168711649194602756306197393705614461377937171079802846384715086730633436329531559130378837355922812340270377065689548022471322258477661029011632906311116675395593415907073104450830942622355283869994985511596721730442498784719846313585080720682979648327566797537202434800212618757977269970561238933521045285724751521761744966891768883113895311439856121064085408704417138692177718027159195168964877314081524566040439772979670305505031784556214712848003961698852073125515844852513173917848617805050788037257800708753271487801887827741562014634142462536422739229850429893534984504807503913650290998276145737345516319808204106390684038922763478044252370952124179911031721369891524035879044413866522642362461416368271131101592133295016128713113326975721461005325028951266680719572178002949937827729951679787427311523883609072989665676970599061022163250159977481620774739189802682138886690)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [38944752108732128964166139625084416,40891863459698680045124049199437317,24015492156780269859370401106793990,265862394982954168886372903193915430409,30830530399281401352353118770599435,4912447133983083493446827644429,34888101777375073651259213396514318,265862394705648344612942549387177367058,38944752137747086360564989118158357,55661182876506036890938361972925225726295194144375898094568521934838699544,34401264525766285696563237355787803,265862475835275876673440246468148991517,33103002145452433817909320525551135,372204529363633854591404245344308794913,2341300879343272075559443289259857728181798,334986226650931677965631449019753174568,38944752137747086234360845190075946,5620277838513471104152997434859958932336875056,1287211732179710479923571814735222447685150040179250737,334986226650931677965757481639330190898,34401264547527393171484336630306356,334986145461851586929980538401551291957,829430722490882611887124342746459633731324248616651903312349500982,334986145461851586930250752176412169783,334986145461851586929980536201991165496,3383679019506195164679838232448158383390542095068301686511282872751675,4753999269073820598275452966461,2814891514334511264904423498508034680886849,11419206704401200025327748303118594524987528790,2253109510309643519265471979055243804342362256502868184201827408975660368374241395904767694426,271182714648602611815201425556213864027,36997581370494795833821169830860381,22068687892318255800852101250422373,2941636919736170488195247740521,54455112777958980425326,247185130983865181002124124100922387458304338502160541744164785093282735393505541036807791,127415866306520974191068094266618875607886161586628196985713730713856876715804372541920138212514305649,1426203646406363384273394833010,23853123972658047252902510973785716,36835133924361464179372770690438774,3288105366537777359709937374841,25963385919706884966298264565880442,4199373111055454801342875604603,3644646608061449760358647895680,25963385923326578659207678086092417,3644646608061449813135206028930,3644632100508784434046025897603,32453915507237153225034192329905798,5199430377267353556949168985735,5397655544949697129464526444168,5556111869978225804651614344841,5476883707463961467058070394506,5159816296010221388152397010571,5278658539781617894542712936076,4753998063689829893392087127694,5051103673118555368540612793999,4753998063689829904389082453648,24015403015424558907461287150884497,24502874092334789106400322591856274,4199313872657059819408840693395,212692057483891333704665096964461598356,2931508511032147689380639905429,212692057483963869696491796881779103382,4912447133983047440458673821336,24015403025097441167866622859056793,34401432944849288853340232105465498,4912454387537965128235332671131,37484250253795169691344663130609308,265863855375866753692341680591165986461,15577564092362419610404890259658398,180786690887050145741343654714395563679,35374988619123491063346348387079840,265862476172011286936547585587996530337,14274088631969260427988175005441735774836397730,38944752137747086576750978258146979,151203619704476464822934643324365668704493481476509514915379229690399373300027865796115124203110373028,1611651070329456825902275018425158424860325,1256566527289907145507705549898970455083604011150341644314338912008714888235115395318506659044801535645350,204621648525601571337586618223614160771671452456616,666203901988615251419393826168992183070533778153652403864140902591888453051525818780966947092909330922479373447698089,993848156205877428237179536917616913653569662451259050,134471354156624449348985499728125682831998405088939,110356576607101796620902541725073395621210079106732,84326752186846292131683700259874751194597518552412647615785728284399132255657807927934265647701616669291836446381,1676260544721728074391595157167801099542558120644515502,217345736799277982472801189212113137052272950101809566729405654931046013067965869630527152,211377857962360542766936602234351286971067476292241394120120087208328099103815469124130481,43829788191502278694578,26773830569670458164952863059580597,8762595218031459423623622881810102,8762981469831269181649889574098615,41945072953197184699051416328705720,42269591506855611425834572349281977,43567606300366547082898871844705978,14274088631965609663631308454577677358383535803,3288206919405948228712668894909,137186285246,1666118846724368421419410788357719806023359,135576196800,26611640600556564756721445286188738,42269383506331905562609613042521795,38944762041267400859782169448191684,137184646853,43893570916712940227541026560743110,202071513781435932508676810424260284477953881315015,21905774932368840270103697900541640,1131152304994536601205443025184499423301455637538341553578117586460774704599407452994629981350323929847503,5013510074547043278077237865642054611103302639723501873720111133241115214318243098130584464676853290794311389955120797392,114098214609,135573313234,24989711405600417246976269611570902,40242836246231619833440647257560792,26936159162678652884555691091957469,33103021952493062383989320865027807,666203901988615251419393854688490983900799546676573860784743142541092325145887942653666629561525422680622304703125219,34401264581377316174745946485429988,690847744849045183325449953228563749073901656353188383919424590630706233689962388289213247662023067341710080065246949,43242770778445114142980012639426279,40242836246231324613532849448195817,1211771632446285860728172188525638312192531815893992867630160764855740672755207911002704443804325593061098,271180036964461581656322210144965105388,38944762048520955777485337659217647,45515836837394956248528956885735154,291121134763639718960558638954847082229,65887010150625506511631089732596156705984235308453672570164984,37159692092101738279995128829875961,4714380351523042100796253968122,36672854840491326939714692990801659,36672854840489556052283616873846524,571202995611899243065972812116897956653516307162552977563689636689553558347447225291779898553691506054909,36673023200336669751432079271696126,40242766921589124758391021220959999,2221528798401352623796457001004328005932800,329669314667792014030970073047151056641,12176773166748799625150492976980727700895405828,1481004571746467187767210688394810408146695,34400759436557670040780546878183176,180791964947377231140621025841147811593,40242826342711010330506043954992906,194751516268134061732313154670074722448657325594385,350923493198474048044319940170211464979,4516285765540217175348414256917,271179955834848555524960163888471217942,329669233399483760924227053562556225305,957917872726771166196340265089409001712146944822089498,2341268975356205881830385299460412090521380,38944762048520955777467745472911142,359576863403677153798818078271645521703,212692057483891333261871188200075466537,271180036964486970131641859677476362026,271180036954583449817358817478283368235,334986226650931673685770582966497187628,334986145461866095072833575474259826478,334986226591489999765774803113902610223,40242836263157024138059985339193136,212692057454238801643807279340403562289,38944752137747086342447234636355378,334986145461851585602031137876040488755,334986145461851585159093107324897466164,247246143931453811874062899689528366902,33103358707245695955364507380619063,5457512813586088828085404078543654785574408190060752737102520961207651233230145181293003263984412664883311291518387590970,40242766921588976751985115715245884,265863855375867962913309200400767260477,40891873363220765341770689896257343,1617090934604280949211939098245918508554052,348928596598719402675954264545849153350,38944762012251852897356972601284423,73348740552325189605193,5457334272644284525615564905125109936647383153366805359750487613758438478188208892984025100735053919454987527505164998475,16458891953818143569227199245614054489710499666,334986226591504508646749811319785658195,40242836246231324793692236832839508,2373971310124390039708249346681830655825750,45039895208108330088133805450452427559903359485193129208673606212295006632633198124937364848046576716779748663612269278631768,1643333277851200350167818181110087466559919368892454748,19960139378827648578792758921860957,129132828510,19311052775673282159532403795105633,19311102310199963560172665677748068,2744207168724452118982367041917144436316006,40288013329350044784487,38676474989982915899096568573675364689925424818956455664246658444309365747648022059511994108378200188705253283485676917069672,107069505615490646057029528997785546517995098511407721356564332,2989205819798157031505740475954141049460589,13069553010992042246355860416995210182237063697913593567089,281815159004983350592168292084633474930,2297891170954439507351533885303,34401264525765547826800286557706104,690804753914660508551703243910664536833602559678689231765629613080907219577748238683683375230050198564912766082193276,150108592576136266832765608537903945515206886328024052401588152619993784791353861910215181213775271806,38944762012251705233330202360158082,190364379786527528689797573576860951731489330009987,5051103673118429267748898936709,38944762048520955687397951949019014,2297891166231496493352251135879,42269215117471162128203851665414024,36997254528935653899748888864331657,26449361533613012557561542568155018,2341268975356205878203607750531360696506251,271180037251692689122488069902327093132,38944762041267400769710189517477773,676054403537713871222463586194028086521804617596965932063904722591270263779477244311453221407394245004462646242678671,289791500822561956476607513468725761936,285803573664171828623017455461854549905,59461415981752675016551666062361036806906173073685667043710875,334986145461851586930250752179633395614,107677697782156332955455546982673157297491663838976164132886432,225985960282158452068882472643519616930,555406625929409567760572181243700776638371,47371563053654512605094,41378651200962698039232371055105959,39025891686939104270054489901701034,41378651200962255371417797554313131,311059554472671179879322269065293731756,2941454345225658593522458630062,370207522650437814187655836135850776495,117293223019939310667490138593108784160217434789813,18290428007267870040801644587693449478474496061128277098207850942377620451667911969917263044253623,334986226650931677965469249056102160312,12163321420428735275814719365679841826739547524187421054906,13732465152881297704364014811889153839608921599601142273979,135891462865046688899370694357103093706484612069144153601709059784804728049269982264476735391028844480,114098476993,13651331163627143277743306867530423793875141148651248048784786511519165505991477280377971402708931,904041075565377921905630841241999991822377204750489541,33103031854804450847416890883315654,1104537906381506617713100182263364248012994331827312592,2248360270018290800717692245971,1256566527289841944939321034129769750533269427710006841340962154613442133039187881838757931822661771565012,33103031852386599208192030580414422,1104537906381506617712450917350901354329115690405533655,29938936276057447151195979118974936,1132574708316795968929658889488231364564954,40973002991963080022816312572418011,329669314667782341296679943664056047580,388071239078751689385285599,36750111991715876575200,338973910638288843731310175021873174497,47375869029320257705954,62723560098646604650467,3000337320195551287385045531183817290814328540724394269775827767877044994358106796350421288357111951757430805507862915392244061149158,16054316579038167120437706286971169922803183736302482414975208320319162697494697899153803750512616,2009110840776696811857920514226550019823597,47374355643907492681710,205712778838913311648423129355998101982504283548446366685403912175,334986145461851586929980536198769940464,4679294934583850790194040221947078162872810378257203636269388517330112176104505991644663579482859888401553393,330042799611146500409759730,3179084428597937832759425865715,29694695638721719507238168057714676,2703769857682865580741826779126,107066489577450831630405440836474270603173593462468647604819960,19797880099580583540143125543131129,18418537597247869988723923753768956,43245751877083526119098124792338431]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 425288375075948539795818235709893376347982679212297908276104586934430098637234892315073145039762577145018417317817423930673987452365683490696786679649008186106590194854655012190511749302683098102976729569626959104259441872608314477665163322436857825202114195228607320905844914753660829632452434139190803812200208066903429156346773933541329829293824773719135190079386533242903332530291788390650289124490388842528929652663577116654056976792790447917895798898528914382881344203590264342014545497427231480215446387485848586689187440537251320966955462900703610932279836741718277901361391706603699420118866525651888663251488987107263428036809301296885149608136576442387262864999992153780229507935882118261461701244821181515392541674287589510966516445136494002374379478289981770114448976748324488514083063896292349483169177226031473885456744418213462260043598875788210107182308684744571983902602311543870067000433445224774736158589837270410687819694604689478728818001024742296801561517289650935622782622291114965596836033556672487128676004911152969684707906392944570850287898573508837238448130582864314991627204977956334523238024332726013180354527852583922413506770640908349235513870136165170434300551652056774481758583362050410447187684808461990048232910752631657854190878145645549173180327313393790703088715728780412001558620682282855603061976405013047017345962684681730577225518046181079701606525761069432168195612793025374389971534635966148187265162293689996389774935674498831826061395124611884022955325447767835947250139737049338626554507452325897598788739659214638985196698194807037416702450923857211672606353571429851098251103889333896506241681078380277694479361637633011324338666509089994231313565283861432363069897192057357951568455939388227726666208766384664567946403570250781433396461835082340955919034722234119930263605800767078428525399347411449619594544535918529241899049316653075841072559273648613864171483852441987455576227323883222063931291823871439277744868557920523627587565477535410937714758403121909084827959625925061717552571475797456341537141925621445406934146481338867105894234666862803782076776697774922639393696632722599139931893038436836019401010866935685583793245739028132582442581980087488511363893195904509203709778947001536411541917982228715714365326694661490374233126076951040346259077320674875884360068810381355777690881004460971358951781249527827599472870726385444289213675142866053361414245230075544427881254518463496272917475245949526122136075968897171648120454046652674589477424164942236873350372900450490984326067695245481803554849833583284065279030881082667056008827488731649808146992806627055050083882636641310464454163069327164130500348349816465667502748153672070956508430414995839437255123437466379964664416391819635587669211529082673543643206816344874423857371590591452382149145508387383689782787445120805028648420375842611471199857284419646351535967379640412093347232131238749368312368062465551967104732009048955131788502456080615885562601891910390903017347251526826449276910463770551423869394189234478587922583686313138325509506956267482474060344819720992952286371060624413021223606259490782415753345517287783851417428825661955428878892428952835867294923903219242201124858659558287890203444538461877244809844189521337962401054915195005443141959280166825746730160282233777582634530726629029929379268334313225616761856922369091749923926777615650220606352662636591512315513362236765540280072711996128806101439139701181445082371815934193459272800186771632281000000907817655337508882303394062100121243903428148634659220902301140668187618000511411226593115296426699978873696509832798443458995518007983753791181649606554243168954622490854354169346559188968024443437009505511508506054938594180063607654607464564844861734786419002596083316401779105131162629244495061222502843733607342034434782754233216858545375727891890588314821082833477002573328424440701348921930528804830540845701670022532574789149704726914678669136088856030202269849943603945330261780556984027591208357981947429092)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25111423198109535113332885581654124277511383157483258131879939,45516143836856096875475240364939268,2416733410593332912086616512520,2248356640289046589891889731593,446118420186129790085994506,4199311454657918706149969074187,4912455596463820780448492328972,25963385919706884966285067473131533,25963385923326578767318260009834510,2009142084206316353665429595411869469874191,14318020388176185384215104365935133688061859856,4516306319640423952865722374162,3248491284247627533779473307667,29856974723800044570442618154555412,4753999269073694484289868011541,34888131550802225155689387042215958,40891863459697646595110361531947031,1486422505706640579242003248976725815695384,7258473630585043336981404548618150312086532377698063456282,27585592439823330492333388519479323,10293792991558385269980920441879242089184267401417559523411343053742832161308214843633510591213252494202345500,23773378450699958707557758138436855767389804573,1101598098692527218811876144030529353151034323624237089,413046755310814839438456815484394333870361783832884797891529512995,239227959201308594727638008130573254016693020736892866296786069914345030936517338153981989,203420686179803956492450486264002153529460177879483830641072663578037547151614935115601958,2060145019929749903983484868647,82523071483277902691296212811720200296195409369511767039173373442082126667528188979908958017861696612845702191144,350926333013140101358080030046031255594,285804709508811731431063030512051755051,1676260544721728074391595157166590254937294052482652204,38944762048520955651366955906537518,980554908393378670689491458097,140912772126152476445967750501308438579,271179956122050645967460099145922779190,8825953877324739502548999936745862007664754246553347960170146554674979496262885205410166403696048023709784129,329669233399483760923632574006180616261,135891462865050172165647419006586240227953835685863608102864100284231521741637194930732637930500757580,341258444614200913996833975057638725687079334980982861,2874788522477691342063081152862347763980366,26936109643867417779956117622102096,140911798570491501165787385638741743698,140913745681813451726148126357649234004,8762912169371864912962428359252054,44217594235110612588481478073161815,388070943804739122054142040,1263277701442455108068966326880870704355417,676071989424573681685740898520316422534098181610220994241665320623094019743739716861632558669583652022058287955548250,45370423192503153462227676698538395039835025700827533075443797059830757492898821193091124944147513934732105854168664075507804,282480259840127418054408643319870986338,38332784119794861436383273064169092529470364834669521532567449341778409493110955685527202519363967841530709907571,8385602143054879473325555974024501323209604725981899054258973418017350284250239640800594515355314226037102711,9926833212999973848497030428254184968670879025267938542143416726721984434775686461962262597809552577251088504,1069699889406013868998261839995,1677031144117637729024191920768487007295612,81323424936646788220217738034521386506337331159270089497853891597138966408937152066291479647468855895847178705022,303082807254484881892887305692878313599,138253991962742876746082888319190014083,5457522664087637931189345107878050043216697031070705364620951145194430194608709206430415799603773791681516512649335117957,10147009080135020636199825374313975932014799214482017359903443522821946029359470199333636653872186292181244039,16588313338018394641036461713513557951453859866891645607461968722274717628939858036659544272246920,44542310872472918786137769783335049,348932491227475346269392866984326142091,212692057483963869696599885471322249356,24015393153007870083274670648596622,33103031856013376667005104130005135,285804709479109633116561196507926567056,285804709201811064316636008327815829649,10714348989236863478627769932972022373512600264784273410168733451737074192875989858881306695407999,14318020388172696730525442357800960131483146628,177735384003760520365056612203318711447033788479850412985051879817,169496124003323447108306287448609429898,1388517565477375516953072143708198825105806,8141604095638547892123627145633143525220549663046100130192,1256566527289907145507705549898970455083600719739369885202446201421369358474854446195771107991577438558609,13732668690003615864693781575792508071997690160757914474899,676050796176306728700180445932342029136365357440515696656044128571191545615462966955794642944142016868029026931939736,289791906777763158809924318839562705306,354246563187936337726579457820912327069,2177945404801116462586411520497713007827360,271179793743935201531046476143653558694,334986145461866094040086127722213677479,40891863459697646811283146866956713,2373975297808347677849115158994580443404715,30830530399282434243902862874024365,4753999269073784576075235334574,55661182876506036890938361972925225726295193985847036926513078056417270191,3387302585072822131430645242290,371667483073317436019634920789999904967030296887635449596573772950666448157882073494037052296947224564618196583036231195990006199,3763492480381030438511077398970,3248480404210452950499029424619,1039012195988138212357133877955029625890321234685363154262348977245769015039473412296335792632,40242766921589124632175881371556345,61846441990025262051576792303910200922375582437207864677431658577259141628,22068687848796336359231651895089661,180786691213871154472293705198686738942,334986226650931673685770576361911228927]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 772315881884573054214441889010226440882996633591656692887146482744623746276567567332998532994861212217444859885162811765279165836193178119856991794331793932473920083644911588766853693960654727261459956808099259443965063438619134436034452603984856455015141848487146177682478219391803435733910361759998093312984275745098352065699092329256185839937354195293851413983790714586508193956969065443442506917430072986682716971834550074748511153698831110289586674259240856808151861181249884097026467713272637328953568653496909839192784215144573993914654264269184996606231561272547681786564968535630927961064850986745149039632593829189117290432392981279150008705598025075677686751289221487881186820788829850644478628157368882851293666071321973917717819327179404489684513886791659868532251657068757092136094375188514103728936090310380078865160726627190044338077956586660750118760760437223994824339973702326602236041284599521897317946922693893044756417900156175888237415459623821109000812624668789855648430340315114691113283349311262640662451459162957456626116416092616760124540350574946610913710414695609052708945342896176442617741898658332712779549030998678623387076715865733606946873718060682675965561310364634949221065404048293767197170348515799663971383634395024511935043564165639445094208668122826609307979585389585560450410812475323629292550526173039653994981185106447248195404430324657497470293555779548300180149458601149175780269741706810087652125226536291266118246813236800801663446377716739848416235203291945442454197347915225486023851376317740859038757760475164726791925170878189433977298050200603299798903225194452838090150904235497883521228875111288491323631059460752869563578354183808677872706391086669088816949356451642826467966927156898253408808196157838896251298093330560506546212653662693537219599202140154582650282682432307633225705198906394177310776492400256355978714563971561427693145035486546443642890699760200661453830210843910257585977563082281742927803932547453300935169126874491827588479867199344173485820981156488245192858621686376645977860028104418754620177190562390365512575684074318467463333912484787663798738353752437387790548227312620670083937579316598893448732144898715591425554139884954416143580015662083136405574380579377407030225904117768500178542623425237954153697694950865281933811710340695487180008079658949377689217544883295707258931969728058879372155008971978361351053891495435656794913491372585830328103819043725834918706219464553460664888325807587064519252019766512001410810196182817851474028573910086847148900533651282715596205227941576955717363136800462291036097483105680296480515709951490021839860865249947815269351478901262785489284436086381559218977200206630552179136832880944171443954344849248150335090576071178429842373789700463376208978526565116963262752978323387878794055779694163489417875122613495039291280977354630921328048503505269095621518195995605890993315162305463956603663883985088746538284267560160038379262413777870122313823108898729399850055641419379503344366775316529538743755511563134217652719850134414942583750380581952364574023506476157619369077841260277344971502829103121204590006237409407027080959864773344001764535986941932091666915597201783170313350064004811397900534825)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [921570136329438242433468261916099306944085352131808833627187747329,760297032675634259988196489846391097636056077808052380476758301188,38944762048520955651369154930252293,329669314667782341148691644515498760710,175401428183101427229613827673078337083423846734345,334986226591503298392764623382986365451,153389468663310784294350712174044064629309967516310806642312645243207944503727000182644131527141726733,112498021908509621475820009055347863115289884623480265897679377,289791906777793382988576456890967005714,289791501060241607873256039778228804116,289791906708468739755433353964437281303,314022167692855073746685016477933382962625095990431283208412928870307574160220805692684609123857937293776037561342488,40891804034950016671849786357062170,289791500535351403258168309819045747228,29856826167367962137818615896119837,265862394982954168886102676221156923934,121319354978374359577964099074269142554329829448224,26611640619901001400292555427682850,40242826342709386692691415841282596,1436888499675966891864996436651135483107625590678002214,7549614500735505621528542875798604100841877822919458419154095506364968,300425406057157998603785636589214997033,1484780446829679599098476485068340066614505056675207722,271180036964486970131713954655714941483,34401432941222658986463332766325292,334986226650931676047007867593627015726,271180767418438420582623332003373390383,180786690857339584946068480707029899824,34401432955729621229871894677822001,329669314529122175530890734953051888178,181245115454917081531463333616715285807625999391283,33207904660844987030069,26936258217225494326579274665302583,60277676139244154356727056080315730933618635659956298635874579398427008625670417903118491188790531890410359462457,343615579333458902830439810956124035642,1633829685563602234205859252460155591136526256242285028184475456105825214209991694438233119292,265862394705648344612942549387177663047,1077398157775928698792307765018267269243075643160757041521729225201943118975616897472985042281212172933740,125703770752719159187607211191646153839816340675181,14385576707224956103737065421041900144237507664018783558423282534363719743000091056739481515301530,13384332784137029502614398996274922590517489919164468081724410697610344016962904505561301056068322,41945241321511058780127383565474532,252563705030939839641123597313348868837,3644784439772255565238909704942,11107034378591728606936492443453446292455037681,1131152304994536597723633994690054441872122487477017184898311874150037313700338654438129320784038943890253,319035490661869588767247785635882048334,1210126202607623820528841126670287281055786351341483488288082006817362791992660171374469421904,42269215107799165185404467014703953,271180036964461582246708094695778294610,60127369413946628963323278210215343128589361794127482395204993017305745339770674105860246985418103891031620688726,7798466497361187465354812509863896914252491594993636888082401096055437686556033164980068245743716843911224153,127415866306520974191068096980275111224387193785375245939243706210393706829645639846942062622816705370,5498034083020999680532604762412949690381209888081475536577886429513753721265637328497847260141767814682649332720053885788,180786690887019920381739585985157634909,43243572981725786817421268131945311,506646052782286946726394455970137815450218886815367313096240064156017702116194,689579754231973120327103480778578327390843512279758311787499197585704294809991970130061878557206587021116013101030250,3268310416200443119517873314668,1131140821727950109716488782187137575508791863305201270359939522354742543449026382377177519421591537163117,44645795069734112220327913933324914465153201971189069700819675686545980820324718997679205247741225954756058520437,180786690857339584503274565343962733430,218001829652820687655492902081750342525,121319355060043456867103957465123348651404796468094,197402040804651032914572155796490132356,43242859928264339102089824987945861,43242859934308968200162970861476742,204715715834672573900997509266607872903,5538217972777853820134142340400721062234876069898404807875822371347032879234768409268410032442621665264566986918110272393,364890610667298150696040607894729399178,13247688091069927215618729153832809405251427218,198373914347080845499216079750791177923708014709290027995698665967481199601400003156043344431482644240944917693836047622794047939332360215551]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 17188993635011417735153260405371224638569335267052043308385927530918596143114853125370030778899305005202914516956962703197714253070832086852796048439111171195200033215199068531244285130445758652546369597705451382773202892790814385511094532046479609819846532025061377398359124696306654490277839953312159882919345416188979778907124591375542829859333432962911414382868909534914462072199181927524686583136393434569520939479931251256525792623171807634346487374281917067932009118654502160082241987686384128236630429368828429210888444018674459356025919033839545979245851628215357378735206221798958773433186388319622625094165025389068577260524495544058176622778266373097706221653628952789526654682136010819162459910084038694994027303973874528594310773750105509785993550925094817443031929395871961795504224344439124482204070544390302175785344602941014657793575734304825467499828078478969445339081926616294421140212989824215469390665500251880290294463168700467569885229275759810443456083702545106825890652714928162265889391290688600304153164904055014830574385404642789133325925169567092305405399454068286568847606805545344679239780226602423490795012508678723574481852843623229620132946138340621789550148324749176934127984196748964149056377717052674290309625174165770654164209759392291644493996132878857730023499893382803767649407867497844387791382046994889257581673923810795697041320011961959028688587756755054715673876589391759860346276177142913696715913540596465726671106425573262121988200257530675923044199005750895904307668587109030220564549067811274823485643354061305281148952671130264345452286398786490328864501346739792841787743735175738044496002589858316147983506925018261616213245190561476752711899483025661645581594306378328824018875972731523540591339371790673192936623856723006447361928310963209784822264992006601309859668243690658048302373421083291111481989959757097677705358432148467022228560924932261662380625796994335289276907249104296957109093545299585654101625230684654429700969869499024147477777126420535524824170029046004289516944621928169048243463413580059545257245319729855888996629655403994895718571611655234110722962570198645041115005223482027569867088651030501102268618577587768115158826953528976092804754390349452625981571246934921063605460102877769725265944766656410289082344943434745375919280842995444654534943962795342925338983819107236736453772901252553679992297521691301199544638819896156014308336098995323484434067904037531139593625785853131799855196031567138074946586002999502041837450213130135105957992722966812768923994083907340969730234880328632401608919228286807703715547520583294442562463218966115963398976001414710007740171758286596436016873994144015731355327317905775477409951115109651138109323473939417485656141959980853297765048634405927120539933994123500757921338724276142543874199855804208266829856105147293490714508544134228727446548261406566519553456677274241110615398504339591703443010279600565884013623029665961513464992375567601754852716813369165768126232932027949083662765017813542531146753143706318956945894275695797629883212029191247498747471679883208056558)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [401546504414265233750728806486720291108759901489477426010223287483,6470875966397212995746605813412654264128181266524670428726537387875533,135619458290398500965447761588866576908962504011793672609692135351985755139144671570499455195382127993,81210194753631472456691774046636089884666236227596708203378725426537994513320596616300297856691051915,36997502145960387247928571922226572,303088081007837899793567166108914687374,303084186705946492017247991068830637498,44645776712785657784040453010542085608428534890368125864791687096751239556604335028706973861053585406066635677124,44645776712785657784040453010542085608429308061206847669352994336817278149971353916448157256878043910653270400477,365738202831140108566859391062360765304252891637406496107339876744738728734057350240141532161021415513001063792877052,5449923915134967991215875611482805473951941759172368911802929518602095983031478830312713821917526108221316607]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12120033576740785349498154800695399851875410764696096848864749536278954469584812468890154094034763144989146654766962946784724083033990388455881228883842693526904628718067048913400931828270431862482179234066377444840054181916193972887619606622221406811488264333468996397674637345975360691764157801028780837138678417814473546314493102166497911016082194232944272311213889068189551444907230696730280390007065573792727905545740115473304330120219064615719411672994747919524270424422495133839529740298151984519544916036478646886985448214334217327864743629402641191230452469609380712949483211349283936497756694127996033100937096753658854404600427642071286538313067713835419999344712827639370136863982545185267697529035939096945617142799372079545321910261553807369998749489809313414292835313450594858777856456870005621808079766260468834700228104700481097520817342905339998475514547628025145465294391302326395393178604363737241722644415703286208595365362473424767730295349725210023064683989180408209918747533686385354038627455520121066611027612288876363624517931844643597058614504479165065570454148274636279933692658903738792328995316319951837639288070184999465601783673570173508004410786041370828945037857276859211362898989525154353233911032607300480644686758251154681377657787523789551005617443259084157945498051562119064032193548044396028727595337191812903053635799121069681070020072870791759565086186068520197671547791741996557813934719859677260560849241269269374887497754856806029520211379681385677679662175201820086469190654718163926688608494423485900642411704974985150089003483924633838661728977324879710456036255490116134042377055115235084769000519237601751861742779404616182671788121747998996738059634444293147851470614955017653259948471861651256641353196509572250148281949377155171307210959959638066813488141720014582812571537658585148818248736717114777904349678182617118176106637996613395240672807173750820982073485908134455074622339083267640278159870009872993018046349868064490641700978068442505654739930532411445634029617155885168571419679207736884264787597296708523086152684628246837605175711319419069669192510529032788000084968252104831055282985028731292136133204750945559989654408784967438415931488590822151680846042252896670968253866314213059345672790465942926254071130949788065989649506641508887240906325126969821399675314565623409505919003593808328844090102668264684846003835060317578467199421078206202991101368780481358038520708886479049513088910285269617168846886696843817971853743803821663873380118706004868609628861200358207454017848921191447400896229234339244378727658118543834074205990942264315391653518177713550060615613410752632903439019093172843128966155646507532002267223228752154935529629862876055546485668862378044667570945875248485229457316316396648991524127212)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [188913894989578510956516947121124528903937700503175,5013510074547171738641573681794413944853914220591879243505714547754645496920941257188407426957488376380883093753295904393,22068776980479164906611444632034954,353595011656118440685056017081438379660,5659251085311628561652273030854769578370176754503249095236430548775454623281807143003645284986889155544309979699019357840,181244044981035926398163225265158865411997170146964,329668746621660526839036609379668762261,289791906470745565996116862691509182104,40891804034951787901651199498919578,38332820853848377894452340255134898107489148000297141648839830028776750080987648010439070443260638085698470125211,38332820853848377894452340255134898107489148000297141648839815055327055500723935782043758646285366233666020286108,4679299420635788317193889191300646741636858886755022173930643314059661875120562471558903502206747346284420765,38332820853848377894452340255134898107489148000297141648839830028776750080982330855027397827914386757406037221022,4679299420635788317193889191300646741636858886755022173930641486245978454014006487255505377987458338841009823,38332820853848377894452340255134898107489148000297141648839856967174929364201535427759186171562392310171526340256,4679299420635788317193889191300646741636858886755022173930646602438345869653507712935824087697039260339248801,4679299420635788317193889191300646741636858886755022173930641486245978460660146446368207967940092956128681634,3228126370077070462981610318575134907997428792136947865665923104398128753690549428478031061138852758458808712922742759076,38332820853848377894452340255134898107489148000297141648839830028776750080993630104347383344005191393856234561189,4679299420635788317193889191300646741636858886755022173930643314059661875121292717537633622606663326602731174,38332820853848377894452340255134898107489148000297141648839830028776750080986983396441177985324186182168329952935,2572472061417274668739408456663573178749346614627812838500729317377746234061481724570462180476956392248200254000524795560,38332820853848377894452340255134898107489148000297141648839830028776750080993630185457209881837468838341604646569,38332820853848377894452340255134898107489148000297141648839815055327055549727919850947254210613195920660685233834,38332820853848377894452340255134898107489148000297141648839815055327055495279417911308740811691531683395004374700,38332820853848377894452340255134898107489148000297141648839830028776750080998947827607095276493909289519787646638,394058394784798640500684853341691272948904881852654763821131773872485994465053099744814897589217010455422694015999663,38332820853848377894452340255134898107489148000297141648839856967174929364201536158005164901977940131333613395632,38332820853848377894452340255134898107489148000297141648839815055327055500723271168045863769169073498773155585713,38332820853848377894452340255134898107489148000297141648839830028776750080998947827686328275449321833184981262002,24957435293893301885103542286693774407238484427671342846248384111981653773240170058738992531837328733658350433262260321361587,38332820853848377894452340255134898107489148000297141648839827035621396827298471529292533040313013830348622110391,38332820853848377894452340255134898107489148000297141648839830028776750080985654168445393068123080773003942928056,72302214167530317875666964580754251697474648444480473922027175914250184096785285361680701393889850889358777884345,38332820853848377894452340255134898107489148000297141648839830028776750080998947016330523007496806637493203082938,212692057483963869696599878874252484283,4199393669582826097960979570367,4679299420635788317193889191300646741636858886755022173930641486245978465978032064401845400198502722081758913,38332820853848377894452340255134898107489148000297141648839830028776750080998946854081149698597726288114385788613,2923872924840597328651607569360796778831568,334986226650931677965757479436548841169,1604452579020448685690954801581464742314041477198618322,763345603592995397116655954948272234294489263425199844,3644646608061449744965485108966,1227449845641530502139228318291551710245937074364936397414023830013367579841819588503284590991523184746215,10294171510061052455411377940052477731383279971363272128748388491781151205602228193451884161021312648022695662,29856945013238510939116907483537135,4753998062509238268276360879858,40891863459700450932625502382071539,334986307721145343909444280301251206905,40891873363220765035453339414568698,2744202514560108774670660899529955756220155,101247788698507841154367541994595316036013583491739690013040386,26936278030309866492907713909137156,4679299420635788317193889191300646741636858886755022173930646602438345869653507742646385030546150461265780486,74125583746306014296586458856075011195848450563143961476701976,2734776686480827492568420990484412523478390387878599679777613897702547608534359836,676059213352923394493805119121399898094540170581508907723303829738737129674578566467110476933743340347540838098771741,212692056859965926832136617351583407904,30039837904208429923339073591686457269270573880448850697060524251542724385,54839703463099742184117926415514785609537552906651333455617833,4679299420635788317193889191300646741636858886755022173930643314059661875120562471558901878731128278142263083,40891873363220617479515155763830572,271180767418438420582497224612979154733,571202994944317723412358425530649189803809860024449240811877328318812174831339173411098317105062719102766,199442100288525663355207428278827586808656528673105048901548951762892271175514668111339311,1633829685563602234205859252474966136537779531147961723470881977235715998620233297280362454832,1069691426925276478632840240945,5392408987113709100628815779053121085174014654463086003718322622308146,30039837904208429923339078341879038040773395405645050347951890797521280819,3666972400416068105876351756797663240877755600640728844856021027397428,5392408987113709100628815779053127067268012090583440497340920518680373,3666972400416068105876351756797663240877755642953280177378223439748918,38332820853848377894452340255134898107489148175546668414471034673387875254849582010889842022020188549679421693751,3763492480380742175149576855352,1747805223165612392653747998189517231202105,3666972400416068105876351756797663240877755600640728844900002566020922,40242826352383154432911458860179259,5278669425574825219746456313660,30039837904208429923339073591686457269270573900257096562097388745446924093,5392408987113709100628815779069454638786199893668699418790649110470462,44174614422435504952351258862136972400936711827838195031870759069945438015,5392408987113709100628815779069454638786219705545031263333564195282752,30039837904208429923339073591686457269270573900257096562097349163028324161,30039837904208429923339073591686457269270573880413787715986780939748646722,30039837904208429923339073591686457269270573880448850697114576247996030787,5392408987113709097635660425810329584984327157469844126981395338239812,44174614422435504927858271895153009978164285839859865234937029569347592005,30039837904208429923339073591686457269270573900257100251482260871678500678,1023633074103378841958686031983602624349503004688252757015745712851516994393434568349665943221427272523591,40891863459700450932555125316394824,289791906470745566143690815281185595209,361878441348591656369014963365093457741121829600171643384783920602074434772810,30039837904208429923339073591686457269270574227073271213442722984708841291,5392408987113709100628815779053127067268012099045921234643324741623628,5392408987113709100628815779069454638786219705545031263333564195282765,30039837904208429923339073591686457269270573880448850697114576243164192590,951961242353660579266944886457995228790587352904496675471046413368561278420455740828718762711161845686095,40242836246231177039593454716755792,3712319155135421304552066076047521045201193362464955931537418799992151721960520882414426442488604866957426652656647118673,1256566527289841951901967827377837169089876391774604434006885110890974867695424551919531918358304230842194,3228126370077070462981610318575134907997428792136947865665923104398107799775262969239334790230834336663186465942208094035,285804709201811064169026026941120454484,35537247895951966520913191889477461,26611551471291587848570910898626390,33103031852387927499872723498966871,24957435293893301885103542286693774407238484427671342846221420873702541525149758838168034666310401598348873472693333324308312,1256566527289841951901967827377837169089876391774604434007615861709640319154526394335890059868132197113689,7339766774163406855874423609645427628001631078384702440820918710581106124722354346795158481482187727880429402,22124647882680307804133707716830138161580908379,2171607183315906560980728738949057347047284048859536624907798468168010660739383963653337358172,41657524977319447509379147341180510025884494831453,204621648525601571581005268208812286973050129784670,82525731955115567468283745841350345353560224296937951251958511785917590362205277674560659163553031976685261659999,157130338340933260937404342979210191782872882782049,1676260545033900396875156731832351840745925584327810914,1039012196230971845599127698514456303954429302142503081150162071620164795376486558911433285478,829421885018197189747188922313823216351112902923654479088160874343,41649098503383251387765122303717956050696059373007066681767981673962530563156356751202644623528123807964719432088551986143080,6253327184634576616538987379333537103070629142319572983659,1676351158135453029134208657396451941024630504339283821,5538029581033483301488842385826885228890493220659128198336036274330839193379458228553318610521485982272965703041028300654,112496354532402129203304231190930091179697918961329848215576431,84326752186846292365307282313724335920716057816685467936726887764096661424767627385497128281530160006532935294832,23238318483541280446175275881047904752504315765,5498034083021036387710552481034869651649272125579722958609647104349142038353548711988049809608641969743583052913998667639,44174614422435504952351258862136972400936549519037719617994083350096650105,2009098880077712182611919666799948358328190,36997412994932236667391085199466367,212692057483963869696599867879135682434,121319355462937779869471894168205012327970356961155,333835044736429137276418601887792618531625933012069121546929159619750435856263,2734776686480827492568421309264440400282188311899955137664660936711828941616291721,4679299420635988574143062895210083215471136080080186107640365502853540911091141536120771115329832538995793802,281816538684193284142797183596667248523,334986226591503298244632217834930053004,2814864261346811340001456716493312160276365,993848156205877432226567256593472214488081452176088974,10714348989235892055266903907540386482250842462752934790264104149507134578040707965534251444707230,612010661875867197393871988212741841388361533899674545071709240043749677383121177960080010016491044341651381745196967,26043505326505768456881824881745908,87771946919828385738580066232403188962961788598333184341679646482374141778049905129201316883796697081,48253156476874172978609169043403088507638643654756218760329798189415952967573314054941951725940116728928842915839]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3931989649170992816149501278728120277474321067906419997733845362551851289772002183543689680960926651540588492135089008603021348735928226852388915166830807110491076126768436187278658443709591313133608449384551872512316252088989757934054273040656606073656747700119299270911971956077333217761154908638750263948244791114215459601462972206058900986225811899828111577304720064962252760896732442521399003017906339750424688684055108651784478225421789761101628386928373411247495422265962735526342065196417145269797448323454705054048622701990799379979020625461641803232548787432738055285994522574709818623298862180500122779734939263919294464803152428872924475622860400581619435566206314643892182724386265983143541927231067935859614998855011234455006378811741932204326945345973053011321021601141341889636305528723506848028797243665237859771596518291087050278077405566840246008203699642942593531693253601851679476849839221961729590321306502438197482499263615826832556949493980492293532207709996122198366784603736142451960527690539854751817302618804720226886721556739260768403369761052765130098602013714722137725188032987903583668428034688885697792353259153370730668399867628391548259689367046621902431323316828186360329347980545977213552831819542130220907693978580074871581970750074838960716288881468013687311178996120841528538937278892892869555231988170613556637141624802240333699298772494901745940886087147534458423973188433247906254566346569186611557333019773428410436052585887059175125385365536010048885410995090363529308239794920900284168913503930762965225362034909155219937757216022900627106243493476844532751945845066781419118135835041648878398278567629290003656881944669063250108619423735238011313286724376478079915142316453339563944114648584363520580995066248554186571755185376692870490758402451447799813949621166206973677887499428475761653867335890930961521784848042571417616061349634522367161955668755866601447399951684361612625695406217373611792035280755518246895221284678938548310765442927182673939176996273763635536346438115200224914873026946945332286323052443229689469204890126650923361718008212841613004182415076982288875890433789666260123298126196136988942539376366079475924923185083588837695701977195523562060690556614945927046817117095834599089546931441161697173284700913450752664999691240443661381801149854697858842389489741850759969096898998291901772851818758529863548282880966544108388063401003140135302440300299770408501260273983828586814298714727792636307702102549721436703187830838482671265887330860879440426333720424683115606388674397246310849400328040625305768615288027811220197983814312179385203946074868895761605639618668878097318612105103444914754163099772461474094871040803394235260169979373277409281475402846826311523460368335744740363864645013118045898624326105179638075685461921646447557575801338883973075922056975614799553197258033022469700007687924360835600554095549386012484822271533802664297693252772282934708869892786600698561780773945538702070512205791701138398150483898415986288132366454437841078146396911356568374893951526674869976547519106286925633147151067655002890035859836138642303915780066435478776445446868832921884280204173946786266626585264555703755274457693495932656647937644840895438914323574795698729753471879551066592246321404413658174746296457053390321184393076485139914112865045248732258661924453472377870226217652022233001138271523374736456489583390398828656635926802064954332155764)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [395289707478435967976068573344820760880313623704856809029505158041368673270412381593759797439756242332217694755070082,87771946927980509079741772318803764581805419383599479032254803095018995069574835655206664336239075609,30830530399283614961624373072929050,1256584572308667982550138323853154915484642010760219621523757908578953758230708626054311321781822575190389,87771946927980508533366146380317463385706758089484786539077879611604754717502595416139834122274185665,3238213283663347449659954553937778853768891081557521057827734726720300239100230808450009890719512956422292092692528734719]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 447312645301882961398788949064913204147772790748924638900060233985848153896677562166991737347022060991707665710571553653639878924273228656219852644302058723754031979923741285614817460109972677984559829303629600871362661363280093808642108339440172804366880918856803570662938095305487096411528198796022844386330374085664141220959832522191474800558505888186318726094023864699918112172712508551834207310746031416600457144742747472972527464417559096925830359537650251860282348617503219388757733484302561285050102173755184375233397026364164675113913152749519311042409737996184306733822513708755746967008059229763323074321263677950844654112673167794437316757078019227564120286573422922794274098821981006220806397104735532028253362167498872262292993861285489454386374917338414206307454764743302462018321669217782404727264182612013044247979406332202927031688912670913971018985236085724148720552051252943415190579154808118890652826079028370626751785976384300466065412773158486154339205948494171659624271323695304859629776852255335900928175797711962763963402658262112547880932463718043950113392783680876504365044857756832952177094472112400105897112229768388907401311058463782888958720125915238670908602634932803145998572284298626709574566041004130561658495024438743988663512473641274145089138218330614452453098970619300436686800548413263140252562003573906760214449339507002198486832589608148270215447637580170134095119441247766402954089852685703426430253868257938086474186356335150527340434651909695736781492587040038965638933956751731491585869739287737528502304827795408613073331144799070181024105723402209321271521475472034728904610098472032205332781073916909074374027372986081194659561307069336882513829550736911228075475338404628265217073226350080195420232493201597521558694960718951681970264978350182507889352974542181349294825360411041690014489724753770707526311406416812213502361302562761085899107307691161851340255619875249893298958586470188100326162967208936589772098258900277066760951651483550659803664130446257599547011129501817620316533659400671141844536961430365312466579296329822721280309776879950242354158551592062320762595085800841758887775016689151515811083299297343719081372937643680478682085449112656479052040059136665211998056850833761072049310434653611809524616212814061817391687748157028265197113838446034461511762941830020909130852044637095146354412342100172743135012150541435603775337010714514571233942249935801132322397861621062511665793278386159895445137874145807801469931121496953797623891157916843640174719384731803005231397475986242509531295194962846264020060967493067897004380498101657223176745503414943735228209364453946672038653227801621817939958699084057959390585736391479531622635026621360861853492408421547076472341976921521607639500222767934475709)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [10714348990231995633521641707838649264475644019685041070559863036582476534027173257199305361564173,93181836479570497475268013209216162269107357229583,87771946927980508229809280727988953980725744520276345512656037245767853510918726452060216836879393301,5659439476153755072756006740015248390023682292007409030712326811565423637470018327675051391707855952255594520137129107991,199442100288525663355207428278827586808655797877652222621030273700775321497002798370365980,109644454167654028951516025482193194570375490671159258934623501924037666187118194253602556972770632229,303082807254484881892779219302358295078,30830500677841897014108343892353575,36997412994932236667391087615386152,8825953877324973195402214196512036926127743374501135770462838254473847247141785032380270387836305732731511339,82528319021554404268985506013510128484858688169459624322771702321906788710225676564308284271373877942806925910640,153391671424397947088639918540601407827466053147562611061327818708511362606949726346928981239847297720,186099059659946522308851758686101840659,10714348990231995633521640713865839108975310610385296083087895172738544093476812845887328920642324,719027789234016323418597627724591241161935199638596231384550268629583856019249736850302390270437621867409,135891462865046690234955558668021954825340609291500089477902749808102063499337125194694325184707535763,719027789234016323418597627724591241161935199638596192471338334656299901054653520443856914343467696628671,48253138119926265622078683269692223058727511289359402035960271419635933828229319631160128945330835922360215905266,217312814856357005783976736407757596571416537800808254030591931914684436762330262402440108173327088755411933059289742442940703743]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 777778077417613676368521369859236673377753852420552650546604248970466982110478362417187406642638350410769593297560955045263606205525979563080915031839753222094268022525966512765823207737311718188778518613496344986790629461906057280741285152784769107505779267857229519999827166656000219812738195224063860556354254593140559500876837684156218081724792582555824901209175931834143047516152379880339794143283550446192480083168692831468794461314023392373472871354261395991076238347908792161643406213555381312473189058419447546097505841254247833642640703658207178504798355081890029244065164871919738646386567187764344826136165662869641465304230293381114071473306752226432680884261574493910496180276152178519837090824920006550181241831524299020041307653445175451097083233263763988073076950759986791899794949501304663906878129247269056643747976908853066694681823574274071280555033396774763759399442051419568895733335634875430981026804085361405025830973815786924465460132429388216013748520047039601233197475953459635603038365179396698455077014838570555758337489043543060729764146333264124246964783923755167267895181647733795650258611063124088528188742987470482026575988603287225075520726744600324215218203705348856154902966016520578744891341838477217620426684379043415286293183657102881662914334159727020464690044973565012667843168120961206052068403530026097738509142391012403605065335225097633891376219142254567622945094458782182794907684217962050210104606481293618897521532776128077860958258363789784467099557296449422488047664364830332183024664862583366048113879132633119793044549831266548094741235096767852168916894057696255513617815285895429806481352000547901127958659420731196330897469076198187237260605917311112688481381276634134580626329356775576185630311366599288766450505665960837603098294826836470467229640797314039064512098522604339969119223333050168755348207716758711067253522675516574962483266140398648222161658376514763596049583574466403541396513740229169507783922918224882997889772097644539742996346795094945073694816634646484867977194688770072606661867269403724266655637684749018405061786000726901242428732457768469862305368087325617444844959955655721165228827235630196400668549557775264479012835088666968489461900488547202574171432361428408283943956241347874913682362349303906818895191507660759079679915590460386785118718236075582526572386759923954926181135023896892609083047863543634170633107592863445644011260308341873207156271386577240823076253100907938560154819595233695454111766273060342711135348597149807949495764275333033818950334934230324620013743013777665106421436527571194227724974316718816227350349189449973773275698890277398436435218501675060475623006304836942311504639747883423842532563377319191964561568512798994473926166388609913798462087343679941839999963764107202978672776303828735790384662557240539432981871407485787567556708)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1307903929471679154482622157454326063107337720994298838267565328564760886295418804673295000835,25486197000732289390596132075445130136865618033586533464543413417140481317325427060578480454023004439406421967695487768310669109100651780,9266305611595467431353345822040854437175929619006039026503307050178549546215030832282316940107654183486858505,522126037712506103938288569906032284750185553938134643134514033233679721772052752754527005938370881598138947358270741,7798466497361421158196587788705845016160944076218358665568436478458490699940051308409162192104212865191355671,346270140607149572258312223732376184088,7358280505843254029150520765549165747832130417632888062566733543861176738126741638255960432001365864028939546,26694136973138362909997292354872606,40891863459697646270785204509779369,72302214163046180416734938697826606498838584286675978780035886057795980123496762279182938822457582742699761575399,5659439520344042451920542032901498939174545598903959206091454258874002787274016328210218408372047486818230802006849725929,131519431174947317958675209217517882184603970233261541985152351268263459414392026089010857190818424304,1039012196048846615239188019282443850639579857503455303047907618368692817043873276214860948982,736945747171438757103057165968233175838267892998541349825313705292241411309202498563501136890375778182653,218678370083949474123876231602260977151]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1140805704983524560885605662680253978457945025601199325037226492589616039549452806757585571220261537544078877964052188849719970065591335240412684833578700697083432954255568496139125207543626553688737050171438789755696902580197959277984133986241010820958486580563014010712000483501865947393854702915859566327770313667094430233051215991112598638588717275190681354972506512092784234535159894569181872953266988485927905670310232248599234781931599816207695559639927141611920083169771206558896378280606662157978639614800325337886445198416906039330952697660462915467498168471260230189647818275848495406868766842905932231963925878803366070954022722765881950056084223486730953943770336420289337676893120642765909852923591078958445158110077783000320095966369898150445339469294814451671706652072132462627010862604685126477816340658616512310134271373316129820127866299337299939141369369571428027908460838140498904075169233215497421016024566383643370895352395891961461860081170411398480860107324789890937458686151278832792835986247286657272438697318384912680941994820005678637423001428489222984661105109219087469985674524709012736371047945335988463087287791104065684152456548890900994299505778643528162449313131431357305044588034465120041229581990345243622275142174165376522406558701638140114386730216449513899953468402840568840228522290324999033426254329352414168602187222153628839104337629613832677515486509474501151972479116908617167238651135049127949294787726341302250766749546009294715678868350690249877524150506307016919701992793508201641659914540631955029342826800534838623577609201256845606544379003892464806766240504296715018051383082187271581163724411665640547087916474577334250787388140060721142926441655103111739029290336183593985138084838514173302034342385166051772717229649483641999170427200627586769904059082364657901300845131526073947093178690970464514075053996230908900887504600024423863629025118169266950233927673406841290176933867049010550732897275837524749974075212885567143068381216051119151456911162582899148931767274277830318663137685166200829030869535461023378086884455005956899821471344157176101558164042509358871241065270648716867692270449689043985198757710690360102486190799554871592160990008721734580408630045334629302098720490638850100287929902152756239579863065042090421156665561095379337483410618335230408971155832783234746258727511595395647038694037257748973091231409908396965408300205516318490885984868795332738165916934961158773825606734215921160941397181214945940098275870650147897561020993229713356651903800551672310909255014018788970020994361443377443726031766499289574615292410247304703310912173496225153876681418155266222854291098476451141387837935912734669372255442339568101472377332598634259601152099813874886738277070072374955319864260662602598053002830369896622979550580)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [38332820853848377894452340255134898107489148000297141648839830028776750080987647929309432027325628665025290937858,4912447133983029388669789578827,40242836255903469112285819234068044,329669314608361219262993334145736156750,157130338400843564443795387540773098955725361030863,93181836463240932520675331510131761846480610436840,69726928122316738256438559417543042733162038101569459765628592666645572515341561604198742490674735011,1340496505093030931862917288468876113684161215292953818277743575754430987091632191972229359524,44174614422437915776304328237415095397259980163829929468988077304705460133,621851243070997046867121118496024302710231324391777875626895862485557595958719751096074250778887374755923486287439783,8511587905556242455528038619778048338220844982185974217641689137486087702426502989407085100378028,38332784104112819584403358004022401655773361225204605276663684479600169762064844153941087476901363650484190160816,3654602106282225358136403929012,402582038136814802204469175,1503459383078209975925743097644222013538068203063512411837884347876640731296287234131669133240,1077386947915617615058161654169828439703158850576401373172386720492916121918756949831374103216097146808253,1752049884424710150069343312490612483714015860841082762726640799304614564779890698583848527809,285804709201802601688288722337874257859,3437802975896320423020829249423259078097481309081625057859644264916946,28162481978542656905386633211275403705312653601115267370335595114256246759,5392408987113709100628815779069454638786160266288519644491046613067753,232516966653777466280794013955183717770286983028168376314694275145527407519728,315254382392009682076126838331031804372604447636598940131509839908207769711059172639802427462641166439847042983503871]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 219274659790170908212821561015521712972006779991753540601518815773157673923512552080783069097257349457843190470420587313618641546767776443063962405259541233174749757548513965373422649697233264701018020320365256663305488442244323910522559757963536323342740899328070896937992326085275339539121552636621839414462203723093506277988207773167489645176903859816688015144361779230783181524387911359842294400191306191272848576244131230509666157491762746389366238898499663538020599508256634266947809359590836435029988991385731475796377997757979915004890740960578783034965573882907110867561573061033330472253164510850531114665475542700929395644568089323632733687298065583136171786217039727448235073426546292576009444629835425077228679343262354276968535903584763936977724009902446486790283186253806091957522182111170908642610031700531978562979882608170399952117228382093803303164209533117434793001438226970060603420649570617193992109082167761601037521988894620437249214434939862345390285191761518415686981394760813129636401793553097002016624043227527120163746311839914484057885060870131334478385123805809388344318405604213560586309106532006142588613346313492577813452227101914579906886284146366199265532231037674192736966352232663380264952412679876651273624052275398609185428927674588128006210976528895566360778890129615481913480716888714476167629331517855104472495063313234295602900868311022148601087426698504506791952753398111941216959433082014200006528184008206165600399991177984567413846701039877442063399711197289871809631934734572541557917864442574032748434891689642046265049946837283130154588659627976959103901085227394192591025458041659788146362219703171364054363271729526989896383442614866220436844592556715164163580804816768544137041158073096190137560238741698563882816972746714171686488251993319678487834435008873895077586469816847257858248775294332455889674503988145846719747106047514724198576454252878792636774651700509091913908686909456808256421588019475586996713355528652286738606780768130792095181559167022998120533083910896064209047274828125756668410028512033338377171799889360655562351476362441550886412620316256576758741996797588235126746412731295017944301756564525991120341070035894466390918178105450883204229971945201445456035226563313662358962293426840839663039257514291514292112209847807842175072672334167990735827150367827682753973420790190597975733861487749818832896636684743028830539018341121128857568283120593473584625699789977792521016520101302062256024765757094168231688202054454279392399033266896166864188512722195471329584921382580237931634094456925071740108607936897372288508654537880652917456998756270927515896998116267337242319982670114223137330362159757110784089504636778041881404841095491308995407702577816503764015938988636212329568674977049547082640815816756995837232789615726870533418479993654493044114607210488039595323464707710423327183132261222237)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [131516961415480665900654498800027885705950200199096696880917034389249124580614087715155114217292540019,573444380925611673650676686362250789163538049358245290329369454935714234184010473456259950095387855005817,334985658634514376574805911455626176636,1414231471828594958295679087072752649885594354072930733231303174493576735486204574791604818703143728845937364713618673195037067683966,30831689114788491701978873265039487,38332820853848377894452340255134898107489148000302078564319912388097998598259850164837013763828824307752086120580,38332820853848377894452340255134898107489148000302078564319912388097998598259850002538122853358328747377303857285,38332820853848377894452340255134898107489148000297141648839830028777196112239796096097426713189003615069905463430,4714342874379803979978128140423,38332820853848377894452340255134898107489148000297141648839815058980943518321053495318154328854726409382432712840,38332820853848377894452340255134898107489148000297141648839830028776839289426918926110974633562625990185487280265,38332820853848377894452340255134898107489148000297141648839830028777196101350095416081239205054988363969582966922,38332820853848377894452340255134898107489148000302078564319912388097998598259850002538119223924412636294560196747,571203542558079628563707176672442229203718125824587667716143384086712142291608735958677836560352615180428,38332820853848377894452340255134898107489148000297141648839830028777196139462385449772475982308627794740560111757,77713256278241229632724327875756884208548221037165242904136774313025858319311039972524832967199504481322155485326,78314483179431330939064034908534954487556395769685772791037840801738103829740379734051539910786005269298330839183,80569084058894210837837936281452718033837051016637759866916840134409024493850403839776690949235383224208988416144,79967857157704109531498229248674647754828876284117229980015773645696778983421064078249984005648882436232813062289,9853441257835905293508650273394437939891246911592760295244397796765772186717069007544861471327671592583014546,9633265390700858428394011467445437593574776672632605307365589268184627590612574465970139690229099526673770643,9486481479277493851650918930146104029363796513325835315446383582463864526542911438253658502830051482734274708,314022468434725911711353571370065085296551100418474627598908722319226169497935190974369538680469163929747956808394902,38332820853848377894452340255134898107489148000297141648839824042832355619698833585061751111149629320941308848279,4679299420635788317193889191300646741636858886755022173930641486245978460660876692346938088430100722888059032,38332820853848377894452340255134898107489148000297141648839830028777062307768604912358579916731006954159218993305,38332820853848377894452340255134898107489148000297141648839815055327055549733901863735832217065512722410361694362,655096685835912065282033494005142714407558154519488347996289217705550571461464099582681941972795302399402439103064220,4679299420635788317193889191300646741636858886755624824746083055187743969514141806385571909311590004571613342,4679299420635788317193889191300646741636858886755624824746083055187743969514141776675013032623920243506522271,249128116522294090354334462590682164472097708138263054182343760632839819669346535044790871464772527440667500030121872933395736736,38332820853848377894452340255134898107489148000302078564319912388097998598259849434551422159901282235316812490914,4679299420635788317193889191300646741636858886755022173930646602438383981943541572560254634492602288399558821,571203542558079628563707176672442229203718125824587667716143384086712142291608728703499371206910503135398,4679299420635788317193889191300646741636858886755624824746083055187743969514141836109433988015837078267996327,5255596000918744785328640605968124699951611856038017848968658876849631578687658845563479067068442151558795480757788846248,314022468434725911711353571370065085296551100418474627598908722298272254211475952278098630662047368307500976273729705,9633265390700858428394011467445437593574776672632605307365589268853818743242217329295270348686697280632367274,2572472061417274668739408456663573178749346614627812838500727509474366728082004744018541486919989357749462653381967456427,1408582106355059155805608702450321951014930751541259900609902812369729060805646691829233387554517956201649637188412112358049083119537008345721005,175401428183083481921464366653289968014589962922158,38332820853848377894452340255134898107489148000297141648839830028777151510749399034851143641752458318346893502639,1191613929833533011846217948923627253693772499026614874303575957437038517685797751707190833685571521587376,78915710080621432245403741941313024766564570502206302677938907284968469222316820109663731248964082894388114598065,38332820853848377894452340255134898107489148000297141648839830028777151499859698354587335482107870241867566262450,9486481479277493851650918930146104029363796513325835315446383582597788791751437005033831668093190702060644531,38332820853848377894452340255134898107489148000297141648839815055327055549733902431712625760774360081188916406452,4679299420635788317193889191300646741636858886755624824746083055187743969514141865816367858186157014932105397,4679299420635788317193889191300646741636858886755624824746083055187743969514141865810323228835877891879315638,826535536858550925525354857190970836467792297571030132778551935180836770254572554447893759458784586082487,91052823015155026116368034068665386028755498666616164167294693155382783009717788270697994370737612984,18172382338862000969649907911283663502428053472063696671816520962828683235533991723670354076743113432220091536405359480166504379021633728,40290121040363933247681,271182714648640091909936496013044623587,32535520613770569788421364706126135,38332820853848377894452340255134898107489148000297141648839830028776750080987648010439070441932310360813759211832,38332820853848377894452340255134898107489148000297141648839830028776750080998947097470064942417771360084748773689,13384336861194378888180205508031867600922939834878837057855890175195371969936985864153659305208134,281816538773337057115110561193148197191,7358117004477141868304208442979711690150700058945650972629056336294242409062946517218988379581979652058622412,676050946501393460731847372755651537254605214016693776409245311449159678243314474015426061347079914320294217313790463]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 79429765824797354695677280753113580448884413187454590814963180114283998398749694385472290257693007956939095069861736400662903182783260226677465620778589472044920766955837529712620182731986968692932851770695100579514075798787041390096836557482767470104000367586290710016122245462739563706342275136355394957884447199147066067970615026007007745303784092870228521298686399131217347551169654190014454323592152394337928040408464767753326771743126318001640361566133376069245872660360599665572168695854672474487307259250519262636667477594805981492487552478349746256654106084215187326415175677605254383443291682885095760755277754767122153421630835982376854831169833508155257756823460528093696946255829920970681996557693659927960285412874774470162306242247024355371014168011878693360794506279001658123943105988288696903783006790671437019645406244538184433802818587494198746841848183025736716369628656808482665504957685882289212724873768742620265042382137628442148991103073373233583937082781295942419789984108117124739155050820331880970739340035194828862601643948089984152730762009993461461100488515136289132706168228673179242304516411212227467407227297548417294931274372697149286968296392329093855521783232821528284344982455535595806512321750363551914758879582330565061913157701987839203193641704636584044538328394862890531661572316720852831232869378845156166378769597004610324077027185896729307580435843354769305856844834483564861194573819755223536437016586943633376064293947694403326415933029863863406356171147456421440858624778621409372288010773331317741462773923962457974821630945387621064168121430270474974438633956425441685558470186008449413516087348866187545633515068279836484358535560746183467820096902397809191035148540633747569834235346289472585440157085982796825072328702247615655232267043168997019342025968471405603916925018422960020093798942562186234386259196358197517633379562318200981679024476569214287530716977413613642818439181339839585328559424239718736807791519569367207599211844217187026776852679046828333402400483664079372782581522468501645165001586206098094659882856219427965024436732795006996490502500924505574332949603233726961654417695882963409866773630254313572545793932149033935397561290980249600885179147703370710320470886312765126697494004408587434076925244125034377313326235539825605439147172181945569304320561640204132822689971116769304566412804931912352194445866448350560772556265793589981303471571191850100471747528868205410415493652242722343379173345545897815372843523071773935732302028386994336341253749782629810438916635446285615954310648573719111719704864222086017750027438759669904248763147947090649750659505786663530396705508937980750003032280341238700959354956146307037550180364201573022282197544139718878663450976682820522024655068528550565245516513964434958921328691783117423130918598100071513306090598742480778298546645271273570884317868461908500451102688730208975481820678913047300849404496317950490158556049445980985909150970988681938886791383549247665984997746393332642755284640872619010665965628760105828871164284752317158303546757085)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [314022468434725911711353571370065085296551100418434184387295887595742790863678842398658843615944373431729727629011630,1633829685685196928285573467599826568875572663980848638369347800461461894257552677662638582447,38332820853848377894452340255134898107489148000297141648839830028776750080987647929309432027325754787805089868464,38332820853848377894452340255134898107489148000297141648839830028776750080993630185536442880497571342840129235635,5715928347119688468549037945005773572550297581839836544452261604502196,314022468434725911711353571370065085296551100418434184387295985675458867469992675454086094322003119759331855381408441,330047522103732358644607675,336186698183844249157650013194605340172694014799158639027582717935000090613166576975725429051929354331991630059514564,6471170542245556477278925146763990822935513468871272183986123375913671,63885367823629128672854858830426718337872551796502890257109071959151700856213602316956881743318278831036155669229,40891863459698679828946869039147759,2057542120823859034581944861865835482176110571122804855265608591807949458010533093253631290103,611520041609481721311840398256400185660266315242840644764478780347305453310491028902403038699820299692804,22149282682604647735483952634833745,330042799737249488999394131,26936159154215434277492537510210480,611520041609481721311840398256400185660266315242840644764478780271072898524230294496980407708492195015619,5009572180864874260986597088958761550508620615742216934101671232886388874904605091207638328223704835896224715,817178185066507785842864454028725025831353978047769552,993848159952413515280067432103012531283619866552150999,40291742756272221924315,611520041609481721311840524246336011589449098830537890811625596408610581496542014919889147019198661241820,1219534633662095825352019738556591347824725434006474369381434944964069437664685788178442422833535663129265231282262553637726964873798164974513151]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 52853324626426669108970789452288386618424843742224241134707904234935904221847573647331285936160712428691362570303896737009078253972137050504958107065775272693039095175708539451334129964090413057977682855248637797506178223439474603077146627876736728462060938899059067600209032525080640984439190288433345776651345380021699665602044258229762073863599255042153260391370318378663677814248666671432984135873158541345618677652238158071707636717433484490910251281217796054596773879881375217945399761932833465730111263969811214144580250514831336513508531122066293026299180573339263604939830196458275953463084366109351296866950219402342415025457566560231174020147544659367048463917676269681787438615029072203637541043694968580881388890718810779097543521392108065342482938319644904545113268205280921599807582995098308144492893319337871187011196728628029000660891674500574889580493420081311554497935181427711592653762315106513685287600834605438910589387281775460138178931878759613136215134538808873667089843800305471540867347908827061385015667853287506200127669825385551746255994287728819868347232795957587107997312212556011540065647659212105461637596219481387970836248234843187819428851411807520444686030557782821913726983280835908868874621974598928571576497677076122970304508442903218097015450123526512086783004954957832594315019915078855240672086270923201669652907857707254262142535938965781561480426046505690595884678867887888490830124887779986404129942389909213355444781741094201309011418405098624609884522693727143912679253348602932977316700676376729220867972906311410081713904979178753754613412549887006896922382414697388069638685199663485785164370187364014308288558328734879107750926970047713039506848329166051511364298483091522834756050487038859502068542258593682167815071793172698272471602181831996014466526653102159530654462910197509945936759155557271070640291828904618043925352359257294609669356045394954860342021068042632341334816293800376201066946296467194407557342636902684691601071294901780101292778071870742306202482112339294442196676566307239710767643046044704873887420416521326525563346751036489911839288113996146326059850337119210874447201491124560364388079410272071013579590297425955486127634617285006197133488298674041615897016902762698066842859844890641437836610353810876495499558511823921977753111996613224467642422971234258472087691548997399500173971282996926520325192304556332365781364409737553627145881996998950446919462078865124064301980124828071176032676313943733300462195595056207772414681254301826662652462811208952731573080034067737201922584504059084713415623576360694483705965079380335592146996055342792251846926975769961675563412255041808074110832808907465078158854849784961969264255963952866847791124961575153810752775552022401469951529514060629419054369625613858778505746283062208137971794097873038021633759766702090272150895632609112847247744882581919168728217)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [42593822820947485648512517830519848,12775562340695495497062671386975384183206979589867017710716,13364980504385576015721542045759506945040971022011119316245,40972864334215018659286595281169723,9112358713291313071725374434238675023023282218617806505627613965735856386196590435381808193449467,112331726993520084243065857721463715490648390216863585162005829260809986958839699438977619820782018894691554659112659418204810452986314478929763186617855]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 8538450557241632832632730924051471428977118330484467688078479689772305899774734679602895331435174956029159781407519898999341066235879803610456132206077083597613074430716333762312402605126354642428068767681901213692982007992105517746269781977031763961720292594240897080011442016377852465285406378282575126843914815827512415953029580257945899357077433804334473641137251423597195352383236263080512061996916330207121054212920970891423549006322957409327665041971992197033445298108843414625856485533227814956300279457604822446901983259810163476356281283376717223427898631402859009223064348686585207310678125942396635878157842500731465020557838679522496643044838323688392324176308804755589771897278113064309479109907776518727876971034726101213444216192870177968656651578258617171822070236782456404170176166618670197192333502741337168903944024646537214916831533650979808888982315176030846163937717466113712634357070616087177263028190602383018083218700823432030909097635696065305668444304396073858760911452414850752231158360703574850392686179642868635649816667804584728740990788336832859616381909497215214344129870824244099524948639168085837823682643443758092561804394441716747535819345682969189579393399285614366388331305809693777360892448389083810226503219270475864315192608572134360386651676209967552858068462004330419949300843285558219570702031938511489234850251403458156668354944951499925153732087499793388756519438741614777411972994722470551732096944396915505789349448363268226992584546783120086990084008237251769031897505687266154551957295832703247332434991485833635015018773222440949615060764028089457854465881187461138846776367035220931465488908944211625779771244255266026713958762602594963060230788310929300807311743533169682223970166101267731493653820810958680785960609711155051299028038030495426786503037977274797721401817017023206866965309356899986061159631741041910304562214119881162599052404378154988051040168028442189087446220100840322048681403778196081955408286941323084865035729635717745394529933102606903600924448686590247632631570307232647067816734175672736913829000690310729400319647370986640063903164362979233823866127946662155756872993136275817299696023545624692311938924717846341845985659114483712991191774566495263865368203903771406944303788062120818722872119647247178235683863753155791082314115836426261362110501131145441180522922686220436700835518783467714124671068172537967533498538778023737190958020597039093693377642819820950994295647544153919284632760337229436643226333348747141321014551910253268236631478702465677923029346349668607719585488224042741425965319141014192781298888431690094795862933729076327542593316587734684676160682894354030032965740766698647883729149650908272306571455022492952692346673340972512437106116525860602011278545936082750487020976114686010025267654663049865334508)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [611520041609481728274487369368355114104311011723183754557031870108133597793309328309170874565436786191933,74648442579282436683574267365283225788606727934917070894101413607308135515755112500144543123042840135,5009572180864874260986596542516430320928901654469350561910610168203712859945991292230516827423674195435957835,4679299420635788317193889191300646741636858886755022173930643314059661875121292717537633622606663326334299757,336186698183844252985405665608599690708087202691283485001693205611155597761217322697317909091951596540235183300914951,26936159154215434277492537510375176,5009572180864874260986597028250358668454465821521105107414144392602441636751760832302761601424036281834385161,831034644314126109630350418674623742216233737615083508652151254809,611520041609481729766457078589572415309663897432357291347462952139426834320445435574849734444484126683072,22561107407028650713902849295075003832292233465758858647662829903370532470183527185372294126334493145769557314934136199294924,184820674550724925706958909879070961960286163872515044277028346628958050756352878630704006277589087480397774352268008263281389567]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 11600317703388018641765923960229478840862586254587349874704181507793402513017419669620134463231187033920577143833020100311859511420038651980793627331250004304363092827553797516030635942021955353960225926113567282191157675181916967271629502493222970188924455090137892569685182466568652771048797800609486045998423748656829151831524444382971578966918319035468248896363923222768219623494066342058808053392471135449043243940007499234124019899776847969148508899247081316660981219615746707072301932571076860595075948185693666860928440015722182733736196653388652824659877998298449372665834788500610665688144721865281006032078067455190073251561607893989105717028723973956857192703824043399458946749187639180548816660682500827957686129146202024656402388935891771189770881798017573082128781421888805310788322802782065325529422534313117774878264562062664538340027467804320679580192806713548407061278878505680556210004159723698161078220813332618927836427239008625819961526193853355880727587750634285155379363710196878999339215265111255405004394580254829755875011694234795938840190207895391731351317675303215157268104200187317587019640981536200541852669435693115356250597817204716537440862710593184826084675652050519934260013241744431762071612186217296245751772140601563211564717875270236765050173242482780687682909519893239755215109070799852604238089356487739574507156890847041277789415604527834796301909673055709504016257252634718949297479710961092653838268827893593014442301219098963171429950987666528533234317972180041401909514723173787964949358790228917261481901341513943227048553870847155930800405791154119489100884002193244848139160153385162994823704743494809609546108765026323996546482569211054385023981129209422669808642767511794735676677422866935410631227207848637526117733677865185275170767493833272131241108459209189446853224470793732952260933221399267468696131127859995174004887833879577622656776614749653656855974363606567497363975866349499864786197771299236018535268833739228680091856218722905411060946108156394476268430566238192522992104416857092799183725679159115142260607103231286577303524391693064106576647445552858423255996415172368681135029683691741617901261355325501286479037901850404119498490810912816237812500403721573165436962987989667796827407573285786023644925251425271478522122594726621129379445994231952195326476397503834958112294391479027237982759041621374170589184920472389824574508043399725733964322152532838005085670349444132828836263118949733504855863750996112653891714141304023462499194266192478133234873555791456382217138046377417161207135595361163375934669266621156329938404819777734326777957480215278866912687120086743671940410134606602928052920173125678556741469592937705119329877410287994942930880178308024245129954821856810941586267874515510561815229611535142207751653)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1112348475743568490200851371367025759646396755202368958206495845426740281518138480879688855914,30831689114788491575878083698667883,620656154408255559114434242052777743110757733038307913148696006929605577887504025652146753752691564683817396033663349,829430722490882611886499883763293505872525894468464963769014825336,175401428183083482408301623105602656685133379580281,3349169333112394303121731529762776089606633751175817677386648648999327843670560916960777675368323549516408179587849236859,169496773040430762485587938308457443708,571203542558136666567694562860684598759054228338058291091185217837266838544177200614884305740824521585109,571203542558136666567694562860684598759054228338058291091185217837266838544177200614884215649038348956142,9270222465539172864025434456158970662311024241918098439491642763375861799914827520847598569992303548497930359507777127001466513728495577027947197475530678165983638204325608025728540363701693295211007]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 55569495641615379177868821766986434278937084415126372997764177970970036552748407192854978881912339525045764873140335924298249015266853125645748244069927277111481003307269381914966927777294590497127848328611754304428578466972698397475359954055198877674054572582836384928760809031475315779675795717961343027154444200434841700851590213691531901115556812069995628963409187994404764662263550438379435496469674095355513280339283834319379333863442373441399454283163683796579858450521088648444847214200448943887894421690828392616841705107274515858591038505585193557978778205161127053832191055487616419441363506271278011961339940205986572990613678953028754757945487383553059661020854785138792240211100080101520759953292769088266911689416336066435137615234281555092584845071582323239077746739125276608628736097543812274652797703522509495157544426252626440345746251719784255750722391906587811444094462921098298228015711422552536763001293219869559684133338163283688072238280163610162848072225595089136345772798888462721594694703392746086346105169936735200463317559573238790882810929689677110554035392005242524690098417242770936721371560472083709416107141741685070547713683159730372210792891964839095507103905819400869259688122412710136179052154388212152055138212922559026367442389020559534676123481947356749749001990864877521051519378757975191977888404369752992082955377421798268062697414804193340474858224898416721098189970382534052041748391472799114254671191766563766243952989249828847521274327789478389406105937464736020626921090913432091412467163001694930621378966060320881781151933029446786975375331921848189847818302014917010780138756431353535635482866874663215182329980191420209467671153526072561174394515100758492100181314301800677016901974046628175378714778792480927493434621325686609133774754546319595652622269066808897461095199791036889190487346036029997211168581516893108294844480450305915364769627477390029847926749666179356511701632536477220802027476267319614553335636667524331029163169420554016346319184708049859624035819342686574201631317034753181650464411085378182013516185810286175135354038674572194737823766023927917279930903332279111204700573035738799077178292789603633638178694087944961905672069392353045511246806552934889316986089349255520261102059241157355085651343469194105138245984334049628378379568625767025978704092771869976514168181197219197418414090285842028876745424059397962962581841218193896253645612948842267790738544978195923195101744962570128342643627287121581301897041649858633353387980512218699266265504160688765285742383487971197204082783574044492586190939944501143121404392215362321382311959434166110627838330263342168033409051564242433887657046705790475498649436802302731506291513469441309612809250678898380014427179452804014612733807620482191269825792208136606226842724)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [571203542558079628564678577823846187035615043056108803119852491727064009044006955565677602827251363197527,38332820853848377894452340255134898107489148175546668414471034671560150779868407820232175770829131035902493176408,4679299420635788317193889191300646741636858908147786671688358724555682468245655221766908540395923631732011609,571203542558079628563707176672442229203718128436009115196332852118612253240353422277934865678495132004954,4679299420635788317201350132738869407354231814728785399447243336915041541249609456675399305358435531794526811,453161404079390359319103413491906693656524490758528183349819845183502476626156766145489947171389015238262829793522268,571203542558079628563707176672442229203718128436009115196332852194849460405768632204931825916836403327581,38332820853848377894452340255134898107489148175546668414471034671560150779868409848492964938617730209252009685598,4679299420635788317193889191300646741636858908147786671688358725180206779644056833108925905424061208562086495,571203542558079628563707176672442229203718128436009115196332852118612253240353446457041463705046737859168,314022468434737110982978611770977322508380978505052725080059726014700307771349665672331445436981803749558476769178210,1039013191181001509111514971697182916557144520423503456268668437873495539572411492324048220826,3712298222218365823542095163325699634434248628292427274321671733749506169129413659849442527171953407748289068367328948891,2572472061417274668739408456663573178749346614627812838500729920028570656192698861796901967163049605519188305231940268701,8511596062155492878314690607167557681246970700069172544793358111115799457277105593472921601421987,314022468434725911711353571370065085296551100418434184387296108275099579113236015044013396322384916264393752392610469,4679299420635788317193889191300646741636858886755624824746083055187743969514141776675010966462463406992634534,571203542558079628563707176672442229203718125824587667716143384086712142291608735957054288894685551375193,1414231471828594958295679087072752649885594360538497094033815629555368567504057560824892521083790961763826797203210454142077016060763,17022185705685933220594439189897800991031933972940348306273006334887370157399105793278504012460892,139445745300979165610916928787301590505689985087716325833905013825532421229165720223824001813583082333,123562539094881661533034616363115862757277235844021638607455460862175043404214119052387122139185071436466687708611184974117189437157407830879,140914395382511031741242093691549922144,2057533168641175340149695955652598262135236510716039169213329405874999510759067485454194553699,571203542558136669054432302532132809623184625895425605527962211219611058079543589868578713863770131772261,75912676393758723425974109626016921086403695248337252973962289125013673808050700003152018579611506727097532003177,15577653234929713199536579652268910,37971137020589300609477045115302767,8511596062155614295120454715234486855803563505459258247511452708964286428819881510939623812084592,571203542558136671043725248171279378244718557607777857101275457962946826508176143953410781230318286386035,69726994941178792609183630680191993362205154528250195986675621077773374537470569393777629210450441076,4697656369090224592449507595590436452113151600658877445079903142745863753010039799411364806316130252796048245,69726994941178792305626778598574332911143138937730751362078697608312472282645154643302468328274113398,69726994941178792305626778597580360100988643063204751104517680567155635011072836687453318447479501687,4697656369090224592446523656171977732260219307169996520039300405841079666705397015550005849334055052542849913,21073691127130314086313234076987991480314647467031042772997974567958497149431657529368775816941715850260340265444057360216955,571203542558079628563707176672442229203718125824587667716143384086712142291608735957054198818294957454205,2341268975924152968441995332342100778234753,12359181533758600569914420111623316561777223609857573565326,8511596062154764362636102893960323255775648021387058068072309812528473558741830191867121660703634,1075147476780135139603916577391984045405569321967774809107078850186174335877113997730219506307832047842195,8511596062155614295120456592630829398688133800978771042216770733372925137686214924001208835355540,1142339819045469265920639845817179005023720775496045700002948380320783479125593342026998638218087957115797,1075147476780135139603916577398319075677668436640643740985777880754484917541040205069250615882991074915222,8511596062154764362636102893960323255775648021387058068072309812528473558741830191867121660703639,16855311717508508564379243698186762147546289284181177520287445191575733575887728315404230913536927,38332820853848377894452340255134898107489148175546668414471034671560150779868407820232178190009134010045674140581,16020941782598006619471773759103630299191738067414850295897044531015803665263452123662601796301734,131243555083042870226712776062331122410175378728152375906234269420111994827739643131439283175793210286,38332820853848377894452340255134898107489148000297141648839830028776750080987648010439070441932310380604968514484,314022468434725911711353571370065085296551100418474627598908722298272254211475952277206165014524367394355092471788481,8511596062154764362628864894491077135719763484527170383309285839516723314316937811689689919370186,978838179259794233771309399774330080840686622480578660286304065739287553179356645366004971457075650606030,33716426877897862907380332502715934225391477806919335064746437881729817490350746856047805554481652750111524307982656571814866,5094205383538313036551354188924573012262496459738055880505088580932367371654601438556851580333782706809967331374711026643,976598434584463812606057515472720471182608628506108048188469981737084864096223457713348408366409751573460,16855311717508508542139019939469106780073748800028465242560132620923311731003121061409030397866971,571203542558079628563707176672442229203718128436009115196332852118612253240353422277934775586710301553629,25783755254881112633793436421734734126486531982221595364939803743613010153223689833072094875447031381801745086787701224616928,77713256278241229632724327875756884208548221037165242904136774307543978201458140586679650467799983503939934991330,8511596062155614332175736166813409778168671883697163046741888997372203139744716452889735255405539,1039013191181001509113392246703509949907326774018042807191735139513925884715415698912921629668,763342680589802393109670327047021828078689175720047590,4697656369090224592447518302644797307201070526174559549831361021741836336968028998853737433578309942692131816,581529036347038422503896043,314022468434741591292782190981656895594340752021954575737353181173527262549844251454507382272851519802368952732070898,5154726865055974934224787691931368639267445858398203190031630795974517515703799886907015321038034357705087796792115966965,4852119457467665333874484663962265685244433460801028559621787902629910372498701309411353756200518205583692893826559620088,469956538493186121370562366146094132941756047894809157277895087589205987812775824061655645530062035681639249395814422857333115897601187961131198847925874352005530629119]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 144977738381316979279406579699627499994911013618670988630174009998825319035572969855990999243492271981814626161958958071448540344650048312368135335394593658984169094213783433537418456358039804696754550885832369080986560697149302772033233381805135111209585148619960028945029880080527887836083464133108783796137453043572941250472798296425672972775840816824946355831830523541456293950548786218065033025076420192445250815610538541659370633256938095026185384358257696175679354350068396332861214534933850479517061822571015565045480732053014402074086999381791093524962830974897025764286833127546824411632283260796412103609608432092141339889280556344750306207934000629561152522304938634669240800661651366796204071196860722897855588446376096233350805605519701113216992033240789344999469869459585671070763961259173583408248713135784853870312471669442994697565867734919677528233328426956113394063641925422304287712289108247275569298068655594266308531952422226746551405687174731531620570021773238457526702594660903519929545580828645894758444943726385071528374211495399106998630961623845071020408332973905241950092416161912313126482740951399620314305653706952815404081723601734260952451292324167027764707928313796581533626740563421519961026342780639987541658243439479397864862518152709600019420610965019131075209344457145329995685671605172866904623692829315752083404446652393079422079841392464877429985395005777283629965560476250881297998370843481509456212105780101854880965388028420740111734344790211572623703426501043567315208403504616788379184432266078421284946582244447732738405973952579078510567666322819359645723015070003181385056845987220648844102573869138211732641894634946540375862516795798027364012950021166735655045334644134146008141951887711929461224976511210487356148309067675396624457368455887168343151706213088304486620589906837851140093493275095751515399845612934113629549059166387789955648073355005201264557135488627565463775517376052650579616804894271027697552379378128864917142034580200062138439569426035852820183694939664691840768988652512481529592946021179155905710432340819852771324752676388543829304052800271540446704397295429796264161093428924795860634779838009510053597596161344479389226222301079991587091245610729389847432639376271165478072006938680289442446024084395007752284561650806441503295007378674245530235224778173944428255407976883273490593243974749830084339419825644996193824365104564626143931721418998664643240433830429919470417645624739730099217353731345849723254524770568509963717152096192417973396852984109887498739750083623307650136683244486670048867112516716990571556585148557197158639444148646491862464391283497825009403397016922918391803350810635604155761168311501767953148893281102897654413500634145213678164745861994158329318892526431603116156319139488909591378385083550513648266816132321230803385973440999370842231843180569121896482480618667889803035562646166544851217407996293612450274032732583254262358047182795255996621713376903951807425454239135730098622829880957781127775327817732808431661663393895651007830914934718888333622155856036757211978799054723831267853698240642959606818064521276330872760)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2069079638509936800122117442144646318011414,8511596062155614295120455709207297009495969009330020670757512819630976699876735863198108189045815,8511596062154764362628864894396695929821105686196501071991672210175122994635011055575855779656841,4242321846482152926486865091524367582347729210277361726640,4526217096461319905216583185612,3359256246698671289800074964028412854740734164429056831733643412233441332669677716076020004936208247785415985101688386799,8511587905556242499992200886907480547519958722728945775064058025043919616721936428104172785743142,8511587911524121359141721726336777046607437925602497892460067690132475635015706521773894183007556,4679299420635788317193889191315479890628956164138843116503884293390170163826952725113558458673356697562625394,4679299420635788317198365646878079457700670756979218048426122608250486874649497007899178765974630926815180161,30411147036412852826456846038921610714264565119849061248794255411616398826613664126885540486075923707572201370364016515462542,8511596062154764362628864894396695929821105728102868359218636699935160797579729794089725687084462,55317554208909955971570240904773766322731269994811659048812517312809528881718310027925521083411465866978726622674,4679299420635788317198365646878086696141878732533153561982233429684910767221106899724686465461987250798704088,8511596062154764362637007519657489788552394669707438442352413484283673875647207862621466070726108,55317554208909955971570245381229343748210659553581277289040620890627332103508105025678804849374297845042415515123,55317554208909955971570240904773766322731269994811659048812517312809528843606019264097221327690195885833479894526,9024097090219983997145223099538171729787116540169398171135]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 39203473937769272740185737671353107860975167545163438880410714222244041235617471075094448973098446263231755127487349765557749115007606350908031243952869149349923437005174903984094437834873140681487288996976643791951496186703890893619726149249973251798111848205858495364668182522805858967776518014249119138837001770423259445902284203597650328436737429682877997942678754734860068751792730921385188625305529290896636222522950970767204715858875776477852869816002934119156352812202148000780669246096426361567676556529533542487303626192485502538412227298870662201288394246563254445074983072758149514735535371696946876044469106494029176448885129706686287972490526084289281116831233525977792241312670986268546471984009814347941068003228119462703652014611654606607653765750036307688438117128632329862533947232097284796559323657817386903666317118454147739116724195699876216367643972909708463420369359189769587324901593429251343889478981008955607444840800242983646054198313431154541829610335670977392805214180595768100908290492639296750027747679273339828622995173696807569846190279711263069646366121409870286260615619746912077584261162681551049212356781940425983505544966223036623030125850532119536086830559274977453983309744675401997590506579429119878359959479238762357961740311391047074659309373425248689283816620018401183320343995159845635251565896711514863804359268998096367950673401950143433368033756565871137720054312786011232118621526683819824717372385326236626927573884647890991292017967772606622871686462203003012321644849766269769861170455596165106564324964487078782044245087704785247492907039700678089918264732141283576895144247106517681735309397530948994762835981508728699589109684116171846327112569314639117534404977242324801138850371680972095592468637595582207502871308391775547037493958643574581319889232283521582035070611112963982925487802780076040759012976082231117354148391890377945408421311072563327302941361191902831593581701415862197136807965353489855943402196004247890795467458063170194618018382725349260245392291565928262146406088873451181281196384646597374153116599189065326750317523993272925025256391669070879082120555168988387046266126283810116201327613782778300129954407002090383976396686996460210735766261140465578524399036726450364125132305226891659305573897777109787115141587062914783941702425955606471586497730568794583695152887531480180739202388805314338624808276801149056930001887612216633034065232025408153776685695258627294414921979029701716294146608964794380613305950463436104397862842456264632802466455191464317707366424657341078082299319530878799789217546055423405156182762665423845504048782777348894771499708751201408397290251892496882264314115391774733050041879923144564095750535437224443536584499507480005962407650626564182882490461995471295733614961970131046190102508009347782600294233864705070416692344715620647052207771616)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6752631129017328634256248788876669403316472222515372280079240368918409262211360507240176985319049457737774690,4679299420635788317193889191300646741636858886755022173930646602438383981943541572584433741180689837168113266,8511596062154764362628864894396695929821105686196501071991663568489418052230603749876568313411403,251163716875143474139367182086096954179103968356029211515357205359780858864818139166783308,2572472061417274668739408456663573178749346614627812838500729317377746234061481626557176968417642829179378731226803320657,1414231471828594958295679087072752649885594354072930733231304278961749700474420618634837399954227668402416565997336013731846665910101,27436395176856734131173232620900952988587179840194324915012911160194335821123534512227008208554335126945508961573901680359310,1039013191181001509109968859179284171120740440209533822264608424093642943680905482620698212257,4679299420635788317193889191300646741636858886755022173930646602438345869652858675828505906077899641210386339,69726994941174813719735486734063673264757617670001439914407441810095910713077328046462296891154610084,561516921119475178519969360812344842731906482995654570285704579534072419100910143778763266206434495968315888902453157,8511596062154764362644244525234822050766367856270481436593242858325276410900854553242678052632487,8511596062154764362644244525234822050766367856275596959943734432193861096291622107615548609247144,8511596062154764362651481530812154312980341042833524430834072232366878946153320652243172623234985,69726994941174813841167143739236109446073031739821458531977534723595484291616162477895333096850569130,571203542558087777704262468498370755368403839285305696834005360066443417436412089535020996802821167888299,16020941782598006619471772765130820143691404658115105308425076666035848311772334535345818673723308,676029001627746632363556742210964430887513362799085369342261026671738103115200425816205821747243300209916460321060781,1142339545505621328663885179186810652367026872183373499156183360808544272099183686690951017326955611666350,83575218564844717870215487902951801466590490338545944856422265821635144132950262117144266685662401891439460071343,1128901077052554496437347408483443448253939704080115609682650255274449103532999424689199501218606791899056,16020941782598006619471774532099221139734882260107506870923895205540008548346746301865314861823921,68544546035092184777801555055813403485514876747997839763506965980545964681892300633252931031587821412998765983666,139445745300979165185958108612923356242057692970071565005878517782876900955331755593438689424943724467,571203542558124444351836674529741703642828337580505968494023063167227367071570701913316838460368839882676,4679299420635955199345628088177002210632895548549653360944271001817461733623413622259776764392222297199589301,571203542558124444351836674529741372237667473974296152933764125184198156889355834921001675589297859835830,1077387221522312943814474019680694120958189762455729293520286684457579599676512325440020268036457903536055,137805307257391905999830269173304542727990040653232805162034176190729795922938580697834068319869712312,1128901077052554496437347408483443337799038208763944370931889443755022233641618725540474046137115600861113,16020941782598006619471772765130820143691404658120220831775568239904432997163102089718689230337978,38332820853849744993039381318788694859325119876765291195676452607904852946191834292168482400938987160761268287420,68544546035092184877925947364788070227185566584148018210462533840052685496261324372782082230685697654408383412158,15253321441563929558611061839476137352506057720393183219225358588224738097819916837681316673730498,8511596062154764362628864894396695929821105686196501071991663568489418076411924371534125899823047,55467860934207481298155167662968283885245755933905637088797314227018707998981713563310274447733428827875874813896,72302214167530317875666972538472484001412520187497313124323022202559137117672506539602669463530551757487198025678,2562195931846859274067229085470798841993075492106238849973972093718965211898860337715069499776366498036979237059271303404780574062546,69726994941171829658655661214897840905109091444496306823244152170701234835885561229801589506421405651,69726994941171829658655661214897854385082425019816204156751695680516571654457772499853623085857093595,571203542558079628563707176672443223122595225762334344452109891014791755480105845015037974498204981508070,8511596062154764362631579765474490591891914779790271720022283027621056659599806434364683110692839,126832543396297728186120802031246910960170377586796131897274207057367328987740831496648681,1388517564178885343582880772555858476578796,4697656369090224535407524900755348307667715120290478546649005746922346512932325980560033075339788786316982255,15083323308652910549581502150784848897041333742938762222729554128555079200579053817816012745958665211385067637002672755794804317291132927]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 14887210527045454429269585957129641480895485824647577262642025169690037303679422196918422469584237616101110296485550336211153360080180158232029455957697740112663384795446554186495479649541272468521543328822649669524397535974963380556980633957124081720422931261872182429074783120690418604787964568985391754710492756545439727926776188789306680464985471643668267918252168136093032154077168384395470054072137093721159775618042186023555867724343940090293621071204282694857025843513241406630541464105859532814370831291659110126818558185150682380031727856484092493298356588753194693263868859446284898784651504681996781929520451702587506984487080365458011623742715041327302149171883213179639871021353384485291690835935547266107911185602333582782358249109379567404815006733779034079047160152653694299378217682153119999634864496027652257727439975687029496510821020620241068808361122204698107453555189479293664975417898131465614263599050936556233292899150179872226603527693484987760199581719741955384946125158537417785487364807961496812984718877759727985903969805620662020241700980902670965214593004579802801835162866098832385570290999550186837859455313179459032215414882362668705128344786045841519679935443350522182295664210677943452310410731669967343406668973354104061679636875398857585233717300801384249077569174553730541230820577881350991085729761195250255716233958622449324476569709401058262639458532324149386365073997823642514738511254967457826734812498085581132626428416925000678910840996118717628483286060832211379434732141719430616476140277209428526788986068947714389165009571068004261119918859182630452858334045479154996713798782890128999959839609649289506030493466518839933529318851711947136375994131824304254305898544633063987570669360997538384339669211861850663284830903620562984029133635000534524122910303195928950187618408778202956342700431707242886858911975723525845037720335568120641548305374099307943979320496651701206532033586139827590972130150387905002519910096858348090341594207300466465329748639992918281434922002487559184283803563964772633781263058468625752607191042308122645746074912072313320079030728432953594937697261219067897716478117809153877834922659535550806300997879151977379357763088911463813232399783740413227445389612373022891874206320354791940306562728977292754076525074298464714148852641214200626708561669942336744133661799241101521065343683375285479980456456049932522701477378931983838058489993532126203681921432799313888106380371356683442940497954228478040366242553467790018620507651483799722130884871566286154123163248652958114782363645102973463477881918117504040346640972831772766018687980904555877425187840266888437158929223535668384582412316849140270383670320220893880165378251559470059834940870155644631784542517899873411859344902946082053410306753707511194990186453797583958818023136700769381078817642669210704217254911783528545401422650195924303379192022402405064502443778981192317877332426775969646585725783010002411610417044996476008494304460107741603953242696217642665883020140730468285121941283673625744525848450879257432726609516537)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [91717390485000317086149685378193062459436011993104,1039013191181001509109968859179284171120740440209533822264607369200368413545823381689211140501,1039013191181001509109968859179284171120740440209533822264607369200368416349818552885610396063,69726994941171829658655661214897733057094497781321736781755707953065312812618870742592215554935863719,21073691127130314086313234076987991480314647467031042772997959757614012236447783532125703626007988297657409003986960420813230,69726994941171829658655661214897733057094498124618697598719071845868837253774356579918547143475968492,69726994941171829658655661214897733057094498124618697598719071845868837253774356432344594553799555583]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 61918142991190989053414382225156528035792920351149194209557948962279734345445680887446531731401891451967409220005109898684602589986969740177807171715061912327366883820944084145969011110150337700620212949286196952762240057996403113015660595986496639682715290070882171320365507054881099024198609272406409676342365282981515963055083248961060076825132242298352442432630125323200453703038859310012086667925057444155872717536692093162750973433038313442173966792339289209983124386055666818291200117900167539840129783356149635208786478410167075530778601406210424297615366613631920502186407672446405009523568239511974207029991279616092075822508189100829799698859865394266079899643076489330951962760350397458678635739946394110722980498791573744769146453746223501490045772648497913256979969856973100281018701628032886637219006395921283235141319865210256923629470356632469550176338075450323590495948312263416958787100600262444239741006329681626376712769947968986564617087829805257806077588620156581385972539388057451449447261464004994239997416611615213696086929357928832646540427440113811495939875148377455951502270613013810385605131025951157665756798380222469205474046594412924730358237004969409477333587127188617884729358218839403763847792069358811397317261458851952868583125161495202797318559779135020526069226447423741333094105790054632899141026225742171322643480147419314887904949498065976048662640885744524753093926480367803006057351471858894870824855430437954992923364100085610182078075886039927340802479038067139945095446544586158535394659848814477654550577885380375362902063567060395395637511970959819141623223310146305940372844068315083319802612866010464754772053625326884063120768117945102020298929568056444843709061623346897467371584971752321381781766775757367164070996521587658792069481795686161734242203821496570318404631018813737014674191188219440055140511858210694972624569297805636491828572782493626728072449425557704212988259197417752725860931198262184197155941834021881618052435130828514864833521910974165391768027796596999066745068866421051782045258247666630182460431091025565477545030242104696879634922787846756434227608266800459374876923053610259992987952652213519675589577155192084454714856955757053601100211829335905891966424200081026803856064575716271047149574845018989836291522556789221446618019756313297737550688677991426129823478856773323207071216423560154464167017932279313733165183280887612298579340049712114564866093000889915829404822519076237694986829975368505232817788907148595458401019535460267405394657888647086204678021689809518144214730983376927414795965563377745497202606193833497666981593716822421845481945518106349402948849247092475207138149344401138498420992449215159533459350748885838851877021903714254029511654035504493916863246658459120947473826071436282326688069855916695605318414973856729999734409844666256043113493220604192163758863294039545414739994297990133436117266807351076720476)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [126832664939087098280025495505283712295012260767765359163160079248091847356639303553890876]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 61 s21 14848 (Replay.Compact.unpack 61 14848 764341307061061644775043559585020420744959966213005293371113114975546200607177512563427618037948916554709333018267376881212205515891198462063435729187473827604803917038819868564101058289739876283998216338539493798079044560581071471134734508315835940035153598390223869780716914590554882860753179086769922264713588302532653233792944)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228273314505726769588634624918566478860562739243934598350241800 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))) 14908
  rw [show get s22 14908 = 62419173374090228273314505726769588634624918566478860562739243934598350241800 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228273314505726769588634624918566478860562739243934598350241800)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = true)
    (b39 : f 39 = false)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b96 : f 96 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228273314505726769588634624918566478860562739243934598350241800 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228273314505726769588634624918566478860562739243934598350241800 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=77 ∨ z.val=78 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=183 ∨ z.val=192 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b38,b39,b49,b60,b61,b62,b65,b76,b77,b80,b86,b91,b96,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b96 : total t p u 96 = false := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b22 b38 b39 b49 b60 b61 b62 b65 b76 b77 b80 b86 b91 b96 b112 b113 b124 b125 b127
